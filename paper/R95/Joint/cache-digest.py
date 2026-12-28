"""Print a deterministic digest from the Mathlib build/lib/lean directory."""
from pathlib import Path as P
from hashlib import sha256
from concurrent.futures import ThreadPoolExecutor
import json
wanted=('.olean','.olean.private','.olean.server','.ir')
files=sorted(p for p in P('.').rglob('*') if p.name.endswith(wanted) and p.is_file())
def item(p):
 h=sha256()
 with p.open('rb') as f:
  while True:
   b=f.read(1<<20)
   if not b:break
   h.update(b)
 return h.hexdigest()+'  '+p.as_posix()+'\n'
with ThreadPoolExecutor(max_workers=8) as pool:
 contents=''.join(pool.map(item,files))

print(json.dumps({'counts':{a:sum(p.name.endswith(a) for p in files) for a in wanted},'sha256':sha256(contents.encode()).hexdigest()}))
