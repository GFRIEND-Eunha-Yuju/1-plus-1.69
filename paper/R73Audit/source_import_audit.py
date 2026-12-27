from __future__ import annotations
import hashlib, json, re, sys
from collections import defaultdict, deque
from pathlib import Path

WORK = Path.cwd()
V170 = Path('/data1/home/zhuty/results/gb169_audit_20261212_01a2683d/results/strict170v2')
source_roots = [
    WORK/'release/paper/article73',
    WORK/'release/support',
    WORK/'release/lean',
    WORK/'release/paper/bridges',
]
agent_root = V170/'journal051/source/agentwork'
if agent_root.exists():
    source_roots += sorted(agent_root.glob('*/scripts'))
olean_roots = [
    V170/'journal051',
    V170/'journal051/evidence76/peer1/mesh108u/hot',
    V170/'mirror051a/lib',
    V170/'rank3',
    V170/'build',
]
source_index = defaultdict(list)
for root in source_roots:
    if not root.exists(): continue
    for p in root.rglob('*.lean'):
        source_index[p.stem].append(p)
        rel = p.relative_to(root).with_suffix('')
        source_index['.'.join(rel.parts)].append(p)

def mod_base(mod: str) -> str:
    return mod.split('.')[-1]

def module_path(root: Path, mod: str, ext: str) -> list[Path]:
    return [root.joinpath(*mod.split('.')).with_suffix(ext) for root in [root]]

def find_source(mod: str) -> list[Path]:
    out=[]
    for root in source_roots:
        p=root.joinpath(*mod.split('.')).with_suffix('.lean')
        if p.exists(): out.append(p)
    out += [p for p in source_index.get(mod,[]) if p not in out]
    if not out:
        out = list(source_index.get(mod_base(mod),[]))
    # dedupe
    return list(dict.fromkeys(out))

def find_olean(mod: str) -> list[Path]:
    out=[]
    for root in olean_roots:
        p=root.joinpath(*mod.split('.')).with_suffix('.olean')
        if p.exists(): out.append(p)
        p2=root/(mod_base(mod)+'.olean')
        if p2.exists(): out.append(p2)
    return list(dict.fromkeys(out))

imp_re = re.compile(r'^[ \\t]*import[ \\t]+([A-Za-z0-9_.]+)', re.M)
root = WORK/'release/paper/article73/Article73.lean'
assert root.exists()
seen_src: dict[Path, dict] = {}
queue=deque([root])
edges=[]
external=[]
missing=[]
collisions=[]
while queue:
    p=queue.popleft()
    p=p.resolve()
    if p in seen_src: continue
    if not p.exists():
        missing.append({'path':str(p),'kind':'source-path'})
        continue
    text=p.read_text(errors='replace')
    seen_src[p]={'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),
                 'lines':text.count('\n')+1}
    for m in imp_re.findall(text):
        if m.startswith(('Mathlib','Batteries','Std','Lean','Qq','Aesop','Plausible','ProofWidgets','Lake','Cli')):
            external.append({'owner':str(p),'module':m,'class':'library'})
            continue
        c=find_source(m)
        if len(c)==1:
            child=c[0].resolve()
            edges.append({'owner':str(p),'module':m,'target':str(child),'class':'source'})
            if child not in seen_src: queue.append(child)
        elif len(c)>1:
            # Prefer article73 source, otherwise deterministic first and record ambiguity.
            ranked=sorted(c,key=lambda x:(0 if '/release/paper/article73/' in str(x) else 1 if '/agentwork/' in str(x) else 2 if '/release/support/' in str(x) else 3,str(x)))
            child=ranked[0].resolve()
            collisions.append({'owner':str(p),'module':m,'candidates':[str(x) for x in ranked],'chosen':str(child)})
            edges.append({'owner':str(p),'module':m,'target':str(child),'class':'source-collision'})
            if child not in seen_src: queue.append(child)
        else:
            o=find_olean(m)
            if o:
                external.append({'owner':str(p),'module':m,'class':'olean-only','objects':[str(x) for x in o]})
            else:
                # Keep Mathlib-like unrecognized imports as library only if the namespace says so.
                missing.append({'owner':str(p),'module':m,'class':'unresolved'})
# token audit on source closure
bad_re = re.compile(r'\b(sorry|admit|axiom|opaque|native_decide|implemented_by)\b|^\s*unsafe\s+(def|theorem|opaque)',re.M)
bad=[]
for p,meta in seen_src.items():
    for i,line in enumerate(p.read_text(errors='replace').splitlines(),1):
        if bad_re.search(line):
            bad.append({'file':str(p),'line':i,'text':line[:300]})
# classify unresolved with likely library names
for x in missing:
    m=x['module']
    if m.startswith(('Mathlib','Batteries','Std','Lean','Qq','Aesop','Plausible','ProofWidgets','Lake','Cli')):
        x['class']='library'
report={
    'root':str(root),
    'root_sha256':hashlib.sha256(root.read_bytes()).hexdigest(),
    'source_roots':[str(x) for x in source_roots],
    'olean_roots':[str(x) for x in olean_roots],
    'source_nodes':len(seen_src),
    'source_edges':sum(x['class'].startswith('source') for x in edges),
    'external_import_edges':len(external),
    'unresolved_edges':len([x for x in missing if x['class']=='unresolved']),
    'collisions':len(collisions),
    'forbidden_token_hits':len(bad),
    'sources':[{'path':str(p),'sha256':m['sha256'],'lines':m['lines']} for p,m in sorted(seen_src.items(),key=lambda x:str(x[0]))],
    'edges':edges,
    'external':external,
    'missing':missing,
    'collisions':collisions,
    'forbidden':bad,
}
(Path(sys.argv[1])/'report.json').write_text(json.dumps(report,indent=2,ensure_ascii=False))
for key in ['source_nodes','source_edges','external_import_edges','unresolved_edges','collisions','forbidden_token_hits']:
    print(f'{key}={report[key]}')
print('ROOT_SHA256',report['root_sha256'])
print('UNRESOLVED_CUSTOM')
for x in missing:
    if x['class']=='unresolved':
        print(x['owner'],x['module'])
print('OLEAN_ONLY')
for x in external:
    if x['class']=='olean-only':
        print(x['owner'],x['module'],'::',';'.join(x['objects']))
print('FORBIDDEN')
for x in bad:
    print(x['file'],x['line'],x['text'])
