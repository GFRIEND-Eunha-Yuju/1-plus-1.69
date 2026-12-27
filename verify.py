"""Offline checks on the GB170 source snapshot. This does not invoke Lean."""
from pathlib import Path
from hashlib import sha256
import argparse
import os
import re

ROOT = Path(__file__).resolve().parent

def require(test, message):
    if not test:
        raise SystemExit('FAIL ' + str(message))

def pins(name):
    pairs = [line.split('  ', 1) for line in (ROOT / name).read_text().splitlines()]
    require(len(pairs) == len({v for _,v in pairs}), name)
    return [(digest, Path(path)) for digest,path in pairs]

def check_files():
    entries = pins('SHA256SUMS')
    paths = {p for _,p in entries}
    for digest,p in entries:
        actual = ROOT / p
        require(actual.is_file() and not actual.is_symlink() and ROOT in actual.resolve().parents, p)
        require(sha256(actual.read_bytes()).hexdigest() == digest, p)
    supplied = {p.relative_to(ROOT) for p in ROOT.rglob('*.lean') if '.lake' not in p.parts and 'scratch' not in p.parts}
    require(supplied == {p for p in paths if p.suffix == '.lean'}, 'Lean source set')
    require(sum(p.parent == Path('lean') for p in supplied) == 43, 'R44 lean')
    require(sum(p.parent == Path('lean/r62_audit') for p in supplied) == 19, 'R62 lean')
    require(sum(p.parent == Path('lean/r63_audit') for p in supplied) == 1, 'R63 lean')
    for folder, count in [('lean',63),('checks',2),('support',1611)]:
        require(sum(p.parts[0] == folder for p in supplied) == count, folder)
    for md in (p for p in paths if p.suffix == '.md'):
        for link in re.findall(r'\]\(([^)\s]+)\)', (ROOT / md).read_text()):
            if link.startswith(('https://','#')):
                continue
            p = ((ROOT / md).parent / link.split('#')[0]).resolve()
            require(p.is_file() and ROOT in p.parents, link)
    print('Verified',len(entries),'files, including',len(supplied),'Lean sources')

def check_records():
    log = (ROOT/'docs/verification.txt').read_text()
    require('STATS 45 failed [] blocked []' in log, 'build')
    require('PASS 1527 checked R44 links (direct=1520)' in log, 'edges')
    for root,names in [('target','pdrumklg'),('exact_target','pdrumklg'),('trace','pdkl'),('data','pdklv')]:
        label='GoldbachBelowTwo.Hydra051.Independent.R44.JournalR44.'+root
        expected='PASS '+label+' binders='+str(len(names))+' goal='
        require(expected in log,root)
        params=[v.split()[2] for v in log.splitlines() if v.startswith('BINDER '+label+' ') and v.endswith(' USED')]
        require(params == list(names),root)
    declarations=(ROOT/'docs/axioms.tsv').read_text().splitlines()[1:]
    require(len(declarations)==108,'axiom audit count')
    for line in declarations:
        decl,value=line.split('\t',1)
        if value=='does not depend on any axioms':
            continue
        m=re.fullmatch(r'depends on axioms: \[(.+)\]',value)
        require(m and set(m[1].split(', ')) <= {'propext','Quot.sound','Classical.choice'},decl)
    print('Recorded checks passed. Legacy R44 numerical theorems retain seven external inputs plus Dirichlet GRH.')

def check_pins():
    dirs=[Path(x) for x in os.environ.get('LEAN_PATH','').split(os.pathsep) if x]
    for name in ['docs/r44-imports.sha256','docs/external-oleans.sha256']:
        entries=pins(name)
        for expected,rel in entries:
            f=next((d/rel for d in dirs if (d/rel).is_file()),None)
            require(f is not None and sha256(f.read_bytes()).hexdigest()==expected,rel)
        print('Matched',len(entries),'object files in',name)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-imports', action='store_true',help='Also compare frozen objects on LEAN_PATH')
    args=parser.parse_args()
    check_files()
    check_records()
    import subprocess, sys
    subprocess.run([sys.executable, '-B', str(ROOT/'paper/R64/replay.py')], check=True)
    subprocess.run([sys.executable, '-B', str(ROOT/'paper/R65/replay.py')], check=True)
    subprocess.run([sys.executable, '-B', str(ROOT/'paper/R66/replay.py')], check=True)
    for n in ['clean1','clean3']:
        require('STATS 336 failed [] blocked []' in (ROOT / 'paper/verification' / (n+'.txt')).read_text(), n)
    for n,line in [('Audit','PASS Article169 dependency traversal'),('Lock45','PASS expanded dependencies')]:
        require(line in (ROOT / 'paper/verification' / (n+'.txt')).read_text(),n)
    paper=ROOT/'paper'
    sources=pins('paper/verification/sources.sha256')
    require(len(sources)==336 and {p for _,p in sources} ==
            {Path("Article169.lean")} | {p.relative_to(paper) for p in (paper/'Article169').glob('*.lean')},
            'sieve source list')
    for digest,p in sources:
        require(sha256((paper/p).read_bytes()).hexdigest()==digest,p)
    modules={str(p).removesuffix('.lean').replace('/', '.') for _,p in sources}
    for n in ('clean1','clean3'):
        log=(paper/'verification'/(n+'.txt')).read_text().splitlines()
        # Concurrent writers can append an elapsed time directly to the
        # preceding name. Parse exact names from the pinned inventory,
        # then check the counts of names, times and completion markers.
        module_pattern='|'.join(re.escape(m) for m in sorted(modules,key=len,reverse=True))
        pattern=re.compile('(?P<mod>'+module_pattern+r')|(?P<time>[0-9]+[.][0-9])|PASS|\s+')
        body=chr(10).join(log[log.index(str(len(modules))+' modules')+1:-1])
        passed=[]
        times=cursor=0
        for token in pattern.finditer(body):
            require(token.start()==cursor,n+' malformed module log')
            cursor=token.end()
            if token.lastgroup=='mod':
                passed.append(token.group())
            if token.lastgroup=='time':
                times+=1
        require(cursor==len(body) and times==len(modules),n+' timings')
        require(sum(line.count('PASS') for line in log)==len(modules), n+' pass count')
        require(len(passed)==len(modules) and set(passed)==modules,n+' module coverage')
    objects=pins('paper/verification/objects51.sha256')
    require(len(objects)==336 and {p.with_suffix('.lean') for _,p in objects}==
            {p for _,p in sources},'object manifest')
    audit=(paper/'verification/Audit.txt').read_text()
    names=['Joint.finite_joint','Joint.Pooled','Joint.Groups','Pricing.Upper','Joint46','joint_count','joint_exponent']
    require(all('Article169.'+name in audit for name in names),'sieve audit')
    extra=['Moment.main_bound','Moment.criterion','Top.rank11','Quadratic.upper',
           'finite47','exact47','Analytic47','count47','exponent47']
    require(all('Article169.'+name in audit for name in extra),'moment audit')
    require('Article169.count47 (h : Article169.Analytic47)' in audit,'conditional count')
    require('Article169.exponent47 (h : Article169.Analytic47)' in audit,'conditional exponent')
    for name in ['count48', 'exponent48']:
        require('Article169.' + name + ' (h : Article169.Analytic48)' in audit, name)
    require(all('Article169.'+name in audit for name in
                ['Analytic48','Five.total','Credit.bound','Credit.envelope','Selberg.price']),
            'signed estimate audit')
    for name in ['count49', 'exponent49']:
        require('Article169.' + name + ' (h : Article169.Analytic49)' in audit, name)
    require(all('Article169.'+name in audit for name in
                ['Analytic49', 'Net.score', 'Late.estimate', 'angular49', 'finite49',
                 'Net.accuracy', 'Level.upper', 'Barrier.price_floor']), 'net audit')
    require('PASS Article169 dependency traversal 52734' in audit,'closure size')
    require('sorryAx' not in audit,'audit axioms')
    for name in ['count50', 'count50_sharp', 'exponent50']:
        require('Article169.' + name + ' (h : Article169.Analytic50)' in audit, name)
    require(all('Article169.'+name in audit for name in
                ['Analytic50', 'R58.RemainderPooled', 'Cut.remainder', 'finite50',
                 'R59.remainder_first', 'Obstruction.compensation', 'Shared.joint']),
            'high sector audit')
    for name in ['count51', 'count51_sharp', 'exponent51']:
        require('Article169.' + name + ' (h : Article169.Analytic51)' in audit, name)
    for name in ['CoreFits.positive_iff','Distribution51.eventual','Reserve51.positive',
                 'Reserve51.correction','Assembly51.net','I11.deficit_bound','explicit51']:
        require('Article169.'+name in audit,name)
    import json
    probes=json.loads((paper/'verification/Nero51.json').read_text())
    require(len(probes)==7 and all(v['audit']['join_passed'] for v in probes.values()),'Nero probes')
    bv=pins('paper/verification/sx51.sha256')
    bvLog=(paper/'verification/BV51.txt').read_text().splitlines()
    require(len(bv)==114 and bvLog[-1]=='STATS 114 failed [] blocked []','BV dependency count')
    require({str(p.with_suffix('')).replace('/','.') for _,p in bv}==
            {s.split()[1] for s in bvLog if s.startswith('PASS ')},'BV module coverage')
    ext=(paper/'verification/External51.txt').read_text()
    for name in ('maximal','distribution','asymptotic','reserve','net_bound','lower',
                 'count_of_margin','exponent_of_margin'):
        require("'Article169.External51."+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in ext,name)
    require(ext.count('(hm : Margin)')==2 and 'sorryAx' not in ext,'external assumptions')
    wider=(paper/'verification/Wider51.txt').read_text()
    for name in ('surplus_of_margin','exponent_of_surplus','eventual','all_coefficients',
                 'score_error','comparison','net_bound','count_of_margin'):
        require("'Article169.Wider51."+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in wider,name)
    require('exponent_of_surplus (hs : Surplus)' in wider and
            'count_of_margin (hm : Margin)' in wider and 'sorryAx' not in wider,'wider conditions')
    route=pins('paper/verification/route52.sha256')
    expected52={p.relative_to(paper) for p in (paper/'Route52').glob('*.lean')} | {
        Path('Check52.lean'),Path('External51.lean'),Path('Wider51.lean')}
    require(len(route)==62 and {p for _,p in route}==expected52,'route set')
    for digest,p in route:
        require(sha256((paper/p).read_bytes()).hexdigest()==digest,p)
    linear=pins('paper/verification/linear52.sha256')
    require(len(linear)==85 and all(p.parts[0]=='GoldbachBelowTwo' for _,p in linear),'linear sieve input set')
    for nm,fs in [('objects52',expected52),('linearObjects52',{p for _,p in linear}|{Path('PreGen52.lean')})]:
        obj=pins('paper/verification/'+nm+'.sha256')
        require({p.with_suffix('.lean') for _,p in obj}==fs,nm)
    for nm,fs in [('route52',expected52),('linear52',{p for _,p in linear}|{Path('PreGen52.lean')})]:
        prog=(paper/('verification/'+nm+'.txt')).read_text().splitlines()
        require(prog[-1]=='PASS '+str(len(fs))+' modules' and len(prog)==len(fs)+1 and
                set(prog[:-1])=={'PASS '+str(p.with_suffix('')).replace('/','.') for p in fs},nm)
    rec52=(paper/'verification/Check52.txt').read_text()
    decl52=re.findall(r'^#print axioms (\S+)$',(paper/'Check52.lean').read_text(),re.M)
    require(len(decl52)==len(set(decl52))==51 and 'sorryAx' not in rec52,'52 declarations')
    for name in decl52:
        require("'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in rec52,name)
    for phrase in ('Barrier52.not_surplus : ¬Wider51.Surplus','Barrier52.not_margin : ¬Wider51.Margin',
                   'J17a.not_margin : ¬External51.Margin','J17a.not_signed_margin :',
                   'J17a.threshold_incompatible :','Joint.Pooled N 188.922148',
                   'Pricing.Upper N 10.205094','Transfer52.seven_improved','Relax52.Bounds',
                   'Checkpoint52.reduction','Mertens52.presieve'):
        require(phrase in rec52,phrase)
    pre=(paper/'verification/PreGen52.txt').read_text()
    for name in ('condition','lower','upper'):
        require("'Article169.PreGen52."+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in pre,name)
    probes52=json.loads((paper/'verification/Nero52.json').read_text())
    require(len(probes52)==8 and all(v['audit']['join_passed'] and v['spec']['theorem'] in decl52
             for v in probes52.values()),'Nero 52')
    import subprocess, sys
    require(subprocess.check_output([sys.executable,'-B',str(paper/'tools/book52.py')])==
            (paper/'targets52.tsv').read_bytes(),'row budgets')
    print('Checked the recorded route exclusions, signed budgets and presieve applications.')


    route53=pins('paper/verification/rows53.sha256')
    expected53={p.relative_to(paper) for p in (paper/'Route53').glob('*.lean')} | {Path('Check53.lean')}
    require(len(route53)==27 and {p for _,p in route53}==expected53,'signed row modules')
    for digest,p in route53:
        require(sha256((paper/p).read_bytes()).hexdigest()==digest,p)
    obj=pins('paper/verification/objects53.sha256')
    require(len(obj)==27 and {p.with_suffix('.lean') for _,p in obj}==expected53,'signed objects')
    prog=(paper/'verification/rows53.txt').read_text().splitlines()
    require(prog[-1]=='PASS 27 modules' and len(prog)==28 and
            set(prog[:-1])=={'PASS '+str(p.with_suffix('')).replace('/','.') for p in expected53},'rows53')
    rec53=(paper/'verification/Check53.txt').read_text()
    decl53=re.findall(r'^#print axioms (\S+)$',(paper/'Check53.lean').read_text(),re.M)
    require(len(decl53)==len(set(decl53))==48 and 'sorryAx' not in rec53,'53 declarations')
    for name in decl53:
        suffix=(' does not depend on any axioms' if name=='Article169.Marked53.sign_counts'
            else ' depends on axioms: [propext, Classical.choice, Quot.sound]')
        require("'"+name+"'"+suffix in rec53,name)
    for phrase in ('S14.original_lower','Joint.Pooled N 174.312','Pricing.Upper N 8.21017',
                   'S18.three_marks','Signed53.finite','Ideal53.cancel','94.34597928 * H N','Ideal53.article'):
        require(phrase in rec53,phrase)
    probes53=json.loads((paper/'verification/Nero53.json').read_text())
    require(len(probes53)==4 and all(v['audit']['join_passed'] and v['spec']['theorem'] in decl53
             for v in probes53.values()),'Nero 53')
    print('Checked the signed sieve source set and its 48 recorded declarations.')


    route54=pins('paper/verification/rows54.sha256')
    expected54={p.relative_to(paper) for p in (paper/'Route54').glob('*.lean')} | {Path('Check54.lean')}
    require(len(route54)==48 and {p for _,p in route54}==expected54,'combined module set')
    for digest,p in route54:
        require(sha256((paper/p).read_bytes()).hexdigest()==digest,p)
    obj=pins('paper/verification/objects54.sha256')
    require(len(obj)==48 and {p.with_suffix('.lean') for _,p in obj}==expected54,'combined objects')
    prog=(paper/'verification/rows54.txt').read_text().splitlines()
    require(prog[-1]=='PASS 48 modules' and len(prog)==49 and
            set(prog[:-1])=={'PASS '+str(p.with_suffix('')).replace('/','.') for p in expected54},'rows54')
    rec54=(paper/'verification/Check54.txt').read_text()
    decl54=re.findall(r'^#print axioms (\S+)$',(paper/'Check54.lean').read_text(),re.M)
    require(len(decl54)==len(set(decl54))==358 and not re.search(r'sorryAx|error:|warning:',rec54),'54 declarations')
    records=[l for l in rec54.splitlines() if l.startswith("'Article169.") and 'axioms' in l]
    require(len(records)==len(decl54),'54 axiom records')
    allowed=[' does not depend on any axioms',' depends on axioms: [propext]',
             ' depends on axioms: [propext, Quot.sound]',
             ' depends on axioms: [propext, Classical.choice, Quot.sound]']
    for name in decl54:
        require(any("'"+name+"'"+suffix in records for suffix in allowed),name)
    for phrase in ('Four54.article','Four54.eventual_count','Four54.roots','185.07293','90.72695','10.50845431',
                   'Joint.Pooled N 125.8','Ux16.obstruction','Net54.removed','Ux17.uniform_sign'):
        require(phrase in rec54,phrase)
    probes54=json.loads((paper/'verification/Nero54.json').read_text())
    require(len(probes54)==4 and all(v['audit']['join_passed'] and v['spec']['theorem'] in decl54
             for v in probes54.values()),'Nero 54')
    require(subprocess.check_output([sys.executable,'-B',str(paper/'tools/balance54.py')])==
            (paper/'balance54.tsv').read_bytes(),'187-row comparison')
    print('Checked the retained four terms, the 187-row comparison and 358 recorded declarations.')


    route55=pins('paper/verification/rows55.sha256')
    expected55={p.relative_to(paper) for p in (paper/'Route55').glob('*.lean')} | {Path('Check55.lean')}
    require(len(route55)==46 and {p for _,p in route55}==expected55,'combined module set')
    for digest,p in route55:
        require(sha256((paper/p).read_bytes()).hexdigest()==digest,p)
    obj=pins('paper/verification/objects55.sha256')
    require(len(obj)==46 and {p.with_suffix('.lean') for _,p in obj}==expected55,'combined objects')
    prog=(paper/'verification/rows55.txt').read_text().splitlines()
    require(prog[-1]=='PASS 46 modules' and len(prog)==47 and
            set(prog[:-1])=={'PASS '+str(p.with_suffix('')).replace('/','.') for p in expected55},'rows55')
    rec55=(paper/'verification/Check55.txt').read_text()
    decl55=re.findall(r'^#print axioms (\S+)$',(paper/'Check55.lean').read_text(),re.M)
    require(len(decl55)==len(set(decl55))==330 and not re.search(r'sorryAx|error:|warning:',rec55),'55 declarations')
    records=[l for l in rec55.splitlines() if l.startswith("'Article169.") and 'axioms' in l]
    require(len(records)==len(decl55),'55 axiom records')
    allowed=[' does not depend on any axioms',' depends on axioms: [propext]',
             ' depends on axioms: [propext, Quot.sound]',
             ' depends on axioms: [propext, Classical.choice, Quot.sound]']
    for name in decl55:
        require(any("'"+name+"'"+suffix in records for suffix in allowed),name)
    for phrase in ('Positive55.eventual','Positive55.point','Positive55.eventual_count','BD17.nine','34.85502293',
                   'Joint.Pooled N 3.305077','34.85496102','13.8025170470689194056161','324.475'):
        require(phrase in rec55,phrase)
    probes55=json.loads((paper/'verification/Nero55.json').read_text())
    require(len(probes55)==4 and all(v['audit']['join_passed'] and v['spec']['theorem'] in decl55
             for v in probes55.values()),'Nero 55')
    print('Checked the full signed lower bound and 330 recorded declarations.')

    route56=pins('paper/verification/rows56.sha256')
    expected56={p.relative_to(paper) for p in (paper/'Route56').glob('*.lean')} | {Path('Check56.lean')}
    require(len(route56)==32 and {p for _,p in route56}==expected56,'combined module set')
    for digest,p in route56:
        require(sha256((paper/p).read_bytes()).hexdigest()==digest,p)
    obj=pins('paper/verification/objects56.sha256')
    require(len(obj)==32 and {p.with_suffix('.lean') for _,p in obj}==expected56,'combined objects')
    prog=(paper/'verification/rows56.txt').read_text().splitlines()
    require(prog[-1]=='PASS 32 modules' and len(prog)==33 and
            set(prog[:-1])=={'PASS '+str(p.with_suffix('')).replace('/','.') for p in expected56},'rows56')
    rec56=(paper/'verification/Check56.txt').read_text()
    decl56=re.findall(r'^#print axioms (\S+)$',(paper/'Check56.lean').read_text(),re.M)
    require(len(decl56)==len(set(decl56))==220 and not re.search(r'sorryAx|error:|warning:',rec56),'56 declarations')
    records=[l for l in rec56.splitlines() if l.startswith("'Article169.") and 'axioms' in l]
    require(len(records)==len(decl56),'56 axiom records')
    allowed=[' does not depend on any axioms',' depends on axioms: [propext]',
             ' depends on axioms: [propext, Quot.sound]',
             ' depends on axioms: [propext, Classical.choice, Quot.sound]']
    for name in decl56:
        require(any("'"+name+"'"+suffix in records for suffix in allowed),name)
    for phrase in ('Balance56.eventual','Balance56.article','Balance56.eventual_count','BE16.difference','48.91130681',
                   'Joint.Pooled N 2.524172','48.9112449','8.002621','206.301666267234','1040.58147434'):
        require(phrase in rec56,phrase)
    probes56=json.loads((paper/'verification/Nero56.json').read_text())
    require(len(probes56)==4 and all(v['audit']['join_passed'] and v['spec']['theorem'] in decl56
             for v in probes56.values()),'Nero 56')
    model=paper/'model56'
    require(subprocess.check_output([sys.executable,'-B',str(model/'verify.py'),str(paper/'rows.tsv')])==
            (model/'report.txt').read_bytes(),'finite moment witnesses')
    print('Checked 220 recorded declarations and recomputed the two finite moment certificates.')

    route57=pins('paper/verification/rows57.sha256')
    expected57={p.relative_to(paper) for p in (paper/'Route57').glob('*.lean')} | {Path('Check57.lean')}
    require(len(route57)==45 and {p for _,p in route57}==expected57,'combined module set')
    for digest,p in route57:
        require(sha256((paper/p).read_bytes()).hexdigest()==digest,p)
    obj=pins('paper/verification/objects57.sha256')
    require(len(obj)==45 and {p.with_suffix('.lean') for _,p in obj}==expected57,'combined objects')
    prog=(paper/'verification/rows57.txt').read_text().splitlines()
    require(prog[-1]=='PASS 45 modules' and len(prog)==46 and
            set(prog[:-1])=={'PASS '+str(p.with_suffix('')).replace('/','.') for p in expected57},'rows57')
    rec57=(paper/'verification/Check57.txt').read_text()
    decl57=re.findall(r'^#print axioms (\S+)$',(paper/'Check57.lean').read_text(),re.M)
    require(len(decl57)==len(set(decl57))==335 and not re.search(r'sorryAx|error:|warning:',rec57),'57 declarations')
    records=[l for l in rec57.splitlines() if l.startswith("'Article169.") and 'axioms' in l]
    require(len(records)==len(decl57),'57 axiom records')
    allowed=[' does not depend on any axioms',' depends on axioms: [propext]',
             ' depends on axioms: [propext, Quot.sound]',
             ' depends on axioms: [propext, Classical.choice, Quot.sound]']
    for name in decl57:
        require(any("'"+name+"'"+suffix in records for suffix in allowed),name)
    for phrase in ('Disjoint57.eventual','Disjoint57.article','Richert57.eventual','AnchorPrice57.residual',
                   '0.161941388287','0.16194047688','2.1193775954','1.508278017','0.6110995784',
                   '197.534852351','6.22412','21064857e-9','0.911001','895.113791'):
        require(phrase in rec57,phrase)
    probes57=json.loads((paper/'verification/Nero57.json').read_text())
    require(len(probes57)==4 and all(v['audit']['join_passed'] and v['spec']['theorem'] in decl57
             for v in probes57.values()),'Nero 57')
    model=paper/'model57'
    require(subprocess.check_output([sys.executable,'-B',str(model/'verify.py'),str(paper/'rows.tsv')])==
            (model/'report.txt').read_bytes(),'finite moment witnesses')
    print('Checked 335 recorded declarations and recomputed the ten third-order model certificates.')

    route58=pins('paper/verification/rows58.sha256')
    expected58={p.relative_to(paper) for p in (paper/'Route58').glob('*.lean')} | {Path('Check58.lean')}
    require(len(route58)==25 and {p for _,p in route58}==expected58,'combined module set')
    for digest,p in route58:
        require(sha256((paper/p).read_bytes()).hexdigest()==digest,p)
    obj=pins('paper/verification/objects58.sha256')
    require(len(obj)==25 and {p.with_suffix('.lean') for _,p in obj}==expected58,'combined objects')
    prog=(paper/'verification/rows58.txt').read_text().splitlines()
    require(prog[-1]=='PASS 25 modules' and len(prog)==26 and
            set(prog[:-1])=={'PASS '+str(p.with_suffix('')).replace('/','.') for p in expected58},'rows58')
    rec58=(paper/'verification/Check58.txt').read_text()
    decl58=re.findall(r'^#print axioms (\S+)$',(paper/'Check58.lean').read_text(),re.M)
    require(len(decl58)==len(set(decl58))==154 and not re.search(r'sorryAx|error:|warning:',rec58),'58 declarations')
    records=[l for l in rec58.splitlines() if l.startswith("'Article169.") and 'axioms' in l]
    require(len(records)==len(decl58),'58 axiom records')
    allowed=[' does not depend on any axioms',' depends on axioms: [propext]',
             ' depends on axioms: [propext, Quot.sound]',
             ' depends on axioms: [propext, Classical.choice, Quot.sound]']
    for name in decl58:
        require(any("'"+name+"'"+suffix in records for suffix in allowed),name)
    for phrase in ('Pool58.eventual','Single58.article','Boost58.eventual','Boost58.article','Boost58.eventual_count',
                   '49.95247574361','Joint.Pooled N 2.466329085','49.95241383696','2.2039959345',
                   '0.151625483853','0.15162451054','0.19688719735','5.71652','197.534851019062','829.154612902'):
        require(phrase in rec58,phrase)
    probes58=json.loads((paper/'verification/Nero58.json').read_text())
    require(len(probes58)==4 and all(v['audit']['join_passed'] and v['spec']['theorem'] in decl58
             for v in probes58.values()),'Nero 58')
    model=paper/'model58'
    require(subprocess.check_output([sys.executable,'-B',str(model/'verify.py'),str(paper/'rows.tsv')])==
            (model/'report.txt').read_bytes(),'finite moment witnesses')
    print('Checked 154 recorded declarations and recomputed the seven crossing-triple model certificates.')

    route59=pins('paper/verification/rows59.sha256')
    expected59={p.relative_to(paper) for p in (paper/'Route59').glob('*.lean')} | {Path('Check59.lean')}
    require(len(route59)==27 and {p for _,p in route59}==expected59,'combined module set')
    for digest,p in route59:
        require(sha256((paper/p).read_bytes()).hexdigest()==digest,p)
    obj=pins('paper/verification/objects59.sha256')
    require(len(obj)==27 and {p.with_suffix('.lean') for _,p in obj}==expected59,'combined objects')
    prog=(paper/'verification/rows59.txt').read_text().splitlines()
    require(prog[-1]=='PASS 27 modules' and len(prog)==28 and
            set(prog[:-1])=={'PASS '+str(p.with_suffix('')).replace('/','.') for p in expected59},'rows59')
    rec59=(paper/'verification/Check59.txt').read_text()
    decl59=re.findall(r'^#print axioms (\S+)$',(paper/'Check59.lean').read_text(),re.M)
    require(len(decl59)==len(set(decl59))==230 and not re.search(r'sorryAx|error:|warning:',rec59),'59 declarations')
    records=[l for l in rec59.splitlines() if l.startswith("'Article169.") and 'axioms' in l]
    require(len(records)==len(decl59),'59 axiom records')
    allowed=[' does not depend on any axioms',' depends on axioms: [propext]',
             ' depends on axioms: [propext, Quot.sound]',
             ' depends on axioms: [propext, Classical.choice, Quot.sound]']
    for name in decl59:
        require(any("'"+name+"'"+suffix in records for suffix in allowed),name)
    for phrase in ('Pool59.eventual','Pool59.article','Shift59.eventual','Shift59.article','Window59.eventual',
                   '55.87604445293','Joint.Pooled N 2.137241935','55.87598254628','1.92328131229',
                   '0.729741328058','0.72973934188','2.0692325365','5.25675948','196.023923','6.699855912831'):
        require(phrase in rec59,phrase)
    probes59=json.loads((paper/'verification/Nero59.json').read_text())
    require(len(probes59)==4 and all(v['audit']['join_passed'] and v['spec']['theorem'] in decl59
             for v in probes59.values()),'Nero 59')
    model=paper/'model59'
    for script,rec in [('verify.py','verification.txt'),('shifted.py','shifted.txt')]:
        require(subprocess.check_output([sys.executable,'-I','-B','-W','error',str(model/script)])==
                (model/rec).read_bytes(),script)
    print('Checked 230 recorded declarations and recomputed the single-band model intervals.')

    route60=pins('paper/verification/rows60.sha256')
    expected60={p.relative_to(paper) for p in (paper/'Route60').glob('*.lean')} | {Path('Check60.lean')}
    require(len(route60)==28 and {p for _,p in route60}==expected60,'combined module set')
    for digest,p in route60:
        require(sha256((paper/p).read_bytes()).hexdigest()==digest,p)
    obj=pins('paper/verification/objects60.sha256')
    require(len(obj)==28 and {p.with_suffix('.lean') for _,p in obj}==expected60,'combined objects')
    prog=(paper/'verification/rows60.txt').read_text().splitlines()
    require(prog[-1]=='PASS 28 modules' and len(prog)==29 and
            set(prog[:-1])=={'PASS '+str(p.with_suffix('')).replace('/','.') for p in expected60},'rows60')
    rec60=(paper/'verification/Check60.txt').read_text()
    decl60=re.findall(r'^#print axioms (\S+)$',(paper/'Check60.lean').read_text(),re.M)
    require(len(decl60)==len(set(decl60))==256 and not re.search(r'sorryAx|error:|warning:',rec60),'60 declarations')
    records=[l for l in rec60.splitlines() if l.startswith("'Article169.") and 'axioms' in l]
    require(len(records)==len(decl60),'60 axiom records')
    allowed=[' does not depend on any axioms',' depends on axioms: [propext]',
             ' depends on axioms: [propext, Quot.sound]',
             ' depends on axioms: [propext, Classical.choice, Quot.sound]']
    for name in decl60:
        require(any("'"+name+"'"+suffix in records for suffix in allowed),name)
    for phrase in ('Pool60.eventual','Pool60.article','Window60.eventual','Direct60.eventual','BQ20.no_margin',
                   '60.91243913292','Joint.Pooled N 1.85744223','60.91237722627','0.58584965117',
                   '0.73315919865','0.73315721247','1.11971445122','5.253439218','186.819001','114.494803631'):
        require(phrase in rec60,phrase)
    probes60=json.loads((paper/'verification/Nero60.json').read_text())
    require(len(probes60)==4 and all(v['audit']['join_passed'] and v['spec']['theorem'] in decl60
             for v in probes60.values()),'Nero 60')
    model=paper/'model60'
    require(subprocess.check_output([sys.executable,'-I','-B','-W','error',str(model/'verify.py')])==
            (model/'verification.txt').read_bytes(),'one-mark dual calculation')
    print('Checked 256 recorded declarations and recomputed the continuous one-mark budget.')

    diagnostic=re.compile(r'\b(sorry|admit|native_decide|axiom|unsafe|partial|implemented_by|run_tac)\b')
    hits=[(str(f),i,s) for f in [p for _,p in sources]+sorted(expected52)+[Path('PreGen52.lean')]+sorted(expected53)+sorted(expected54)+sorted(expected55)+sorted(expected56)+sorted(expected57)+sorted(expected58)+sorted(expected59)+sorted(expected60)
          for i,s in enumerate((paper/f).read_text().splitlines(),1) if diagnostic.search(s)]
    require(hits==[('Article169/I15.lean',3,'/-! Discrete partial summation for the single-residue early sieve. -/')],
            'token scan including mathematical prose')
    records=(paper/'verification/Article169.txt').read_text()
    require('sorryAx' not in records and 'Article169.joint_exponent' in records,'root axioms')
    for name in ['Moment.sharp_density','Moment.main_bound','Moment.criterion',
                 'Top.rank11','Quadratic.upper','finite47','exact47','count47','exponent47',
                 'Dilate.density','Dilate.main_bound','Credit.suffix_lower','Credit.deficit_le',
                 'Credit.pooled','Five.vanish','Five.total_bound','Selberg.upper',
                 'Balance.count_groups','finite48','sufficient48','from47','count48','exponent48',
                 'Net.main_bound','Window.comparison','Early.total_upper','Early.variation',
                 'Late.approximation','Net.accuracy','Net.pooled','Net.signed_accuracy',
                 'Barrier.price_floor','Level.no_small_plan','Level.better','Level.upper',
                 'angular49_eq','finite49','from48','count49','exponent49',
                 'Layer.prime_moments','Layer.local_bounds','Centered.moments','Obstruction.truncated',
                 'Obstruction.price_floor','Obstruction.gap','Obstruction.compensation','Obstruction.necessary',
                 'M68.total_upper','M68.variation','M70.early_lower','M70.pooled_of_adverse',
                 'Counts.score_lower','Counts.survivors','Counts.strict_pairs','Counts.excluded',
                 'Shared.joint','Shared.angle','Removed.remainder_bound','R57.sumAP_cut',
                 'R59.firstLoss_kept','R59.remainder_first','R59.accuracy','R60.adjusted_margin',
                 'finite50','from49','count50_sharp','count50',
                 'exponent50',
                 'CoreFits.interval',
                 'CoreFits.positive_iff',
                 'Savings.transfer',
                 'Savings.three',
                 'Savings.cost_le',
                 'Savings.price_bounds',
                 'Savings.old_balance',
                 'Model.precision',
                 'Model.nonneg',
                 'Model.lower',
                 'Model.finite_form',
                 'Concentration.survivors',
                 'Concentration.wide',
                 'Concentration.pairs',
                 'Concentration.angular',
                 'Concentration.old_joint',
                 'Progression51.identity',
                 'Progression51.precision',
                 'Progression51.lower',
                 'Progression51.balance',
                 'Progression51.of_bv',
                 'F03.main_cells',
                 'F07.cost_cells',
                 'F18.term_eq',
                 'F19.adverse_split',
                 'G10.tariff_gap',
                 'G11.raw_add_dead_ap',
                 'G12.grouped',
                 'G14.term_eq',
                 'G15.term_eq',
                 'G18.fixed_level',
                 'G19.form_moment',
                 'H03.coeff_le_strong',
                 'H06.total_rebate',
                 'H07.psiErr_le_bv',
                 'H09.weighted_bv',
                 'finite51',
                 'analytic51_iff',
                 'from50',
                 'count51_sharp',
                 'count51',
                 'exponent51',
                 'sieve51',
                 'Diagonal51.coeff_bound',
                 'Diagonal51.exact_main',
                 'Diagonal51.approximation',
                 'Diagonal51.balance',
                 'Distribution51.eventual',
                 'Distribution51.transfer',
                 'Assembly51.angle',
                 'Assembly51.early',
                 'Assembly51.initial_positive',
                 'Assembly51.original',
                 'Assembly51.floor_original',
                 'Assembly51.of_budget',
                 'Assembly51.finite',
                 'Assembly51.of_distribution',
                 'Assembly51.count_lower',
                 'I10.G_eq',
                 'I12.tariff_log_lt',
                 'I13.fixed_level',
                 'I14.fixed_level',
                 'I15.variance_bound',
                 'I16.deficit_radius',
                 'I17.eligible_lt',
                 'I18.weighted_error',
                 'I19.of_bv',
                 'target51_pos',
                 'signed51',
                 'explicit51',
                 'point51',
                 'I11.tail_bound',
                 'I11.deficit_bound',
                 'Reserve51.margin',
                 'Reserve51.early',
                 'Reserve51.common_lower',
                 'Reserve51.positive',
                 'Reserve51.correction',
                 'Reserve51.adaptive_lower',
                 'Reserve51.net_lower']:
        require("'Article169."+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in records,name)
    endpoint=(paper/'verification/Endpoint.txt').read_text()
    require("Article169.principal_at_threshold" in endpoint and
            "Moment.main_bound le_rfl tower_facts.left" in endpoint and
            'Dilate.main_bound le_rfl tower_facts.left' in endpoint and
            'Net.main_bound le_rfl tower_facts.left' in endpoint and
            'Early.total_upper le_rfl tower_facts.left' in endpoint and
            'Counts.strict_pairs le_rfl tower_facts.left' in endpoint and
            'Obstruction.price_floor le_rfl tower_facts.left' in endpoint and
            'Article169.finite_at_threshold51' in endpoint and
            'Article169.strict_at_threshold51' in endpoint and
            'sorryAx' not in endpoint,'principal term endpoint')
    expected=(paper/'rows.tsv').read_text().splitlines()[1:]
    require(len(expected)==191 and sum(x.endswith('NONNEGATIVE') for x in expected)==1,'row sheet')
    print('Recorded article checks passed. Analytic estimates remain open.')
    if args.check_imports:
        check_pins()
