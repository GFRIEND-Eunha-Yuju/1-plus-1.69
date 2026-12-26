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
    for folder, count in [('lean',43),('checks',2),('support',1611)]:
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
    for n in ['clean1','clean3']:
        require('STATS 256 failed [] blocked []' in (ROOT / 'paper/verification' / (n+'.txt')).read_text(), n)
    for n,line in [('Audit','PASS Article169 dependency traversal'),('Lock45','PASS expanded dependencies')]:
        require(line in (ROOT / 'paper/verification' / (n+'.txt')).read_text(),n)
    paper=ROOT/'paper'
    sources=pins('paper/verification/sources.sha256')
    require(len(sources)==256 and {p for _,p in sources} ==
            {Path("Article169.lean")} | {p.relative_to(paper) for p in (paper/'Article169').glob('*.lean')},
            'sieve source list')
    for digest,p in sources:
        require(sha256((paper/p).read_bytes()).hexdigest()==digest,p)
    modules={str(p).removesuffix('.lean').replace('/', '.') for _,p in sources}
    for n in ('clean1','clean3'):
        log=(paper/'verification'/(n+'.txt')).read_text().splitlines()
        passed=re.findall(r'Article169(?:[.][a-zA-Z0-9]+?)?(?=PASS|Article169|[ \t\n]|$)',"\n".join(log))
        require(sum(line.count('PASS') for line in log)==len(modules), n+' pass count')
        require(len(passed)==len(modules) and set(passed)==modules,n+' module coverage')
    objects=pins('paper/verification/objects50.sha256')
    require(len(objects)==256 and {p.with_suffix('.lean') for _,p in objects}==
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
    require('PASS Article169 dependency traversal 51525' in audit,'closure size')
    require('sorryAx' not in audit,'audit axioms')
    for name in ['count50', 'count50_sharp', 'exponent50']:
        require('Article169.' + name + ' (h : Article169.Analytic50)' in audit, name)
    require(all('Article169.'+name in audit for name in
                ['Analytic50', 'R58.RemainderPooled', 'Cut.remainder', 'finite50',
                 'R59.remainder_first', 'Obstruction.compensation', 'Shared.joint']),
            'high sector audit')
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
                 'exponent50']:
        require("'Article169."+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in records,name)
    endpoint=(paper/'verification/Endpoint.txt').read_text()
    require("Article169.principal_at_threshold" in endpoint and
            "Moment.main_bound le_rfl tower_facts.left" in endpoint and
            'Dilate.main_bound le_rfl tower_facts.left' in endpoint and
            'Net.main_bound le_rfl tower_facts.left' in endpoint and
            'Early.total_upper le_rfl tower_facts.left' in endpoint and
            'Counts.strict_pairs le_rfl tower_facts.left' in endpoint and
            'Obstruction.price_floor le_rfl tower_facts.left' in endpoint and
            'sorryAx' not in endpoint,'principal term endpoint')
    expected=(paper/'rows.tsv').read_text().splitlines()[1:]
    require(len(expected)==191 and sum(x.endswith('NONNEGATIVE') for x in expected)==1,'row sheet')
    print('Recorded article checks passed. Analytic estimates remain open.')
    if args.check_imports:
        check_pins()
