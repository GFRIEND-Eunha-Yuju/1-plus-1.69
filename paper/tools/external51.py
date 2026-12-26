"""Build the recorded external BV dependency from source and check both BV applications.

From paper/ after lake build Article169:
    lake env python3 tools/external51.py /path/to/sx349 /new/workdir --jobs 4
The work directory must be new. No dependency is downloaded by this script.
"""
from pathlib import Path
from hashlib import sha256
from graphlib import TopologicalSorter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import argparse, os, re, shutil, subprocess

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path)
parser.add_argument("work", type=Path)
parser.add_argument("--jobs", type=int, default=4)
args = parser.parse_args()
if not 1 <= args.jobs <= 32:
    parser.error("--jobs must be between 1 and 32")
work = args.work.resolve()
work.mkdir(parents=True)
lean = shutil.which("lean")
if not lean:
    raise SystemExit("Lean required")
version = subprocess.check_output([lean, "--version"], text=True)
if "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version:
    raise SystemExit("Unexpected Lean revision")
paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work)]+paths))
src = {}
manifest = (root/"verification/sx51.sha256").read_text().splitlines()
for line in manifest:
    digest, name = line.split("  ", 1)
    if not re.fullmatch(r"Vendor/[\w/]+\.lean", name):
        raise SystemExit("Unexpected vendor filename " + name)
    data = (args.source/name).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise SystemExit("Source mismatch " + name)
    p = work/name
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(data)
    src[name[:-5].replace("/",".")] = Path(name)
if len(src) != 114 or len(manifest) != 114:
    raise SystemExit("Wrong external module count")
deps = {}
for n,p in src.items():
    refs = re.findall(r"^(?:(?:public|meta|private) )*import +([\w.]+)",(work/p).read_text(),re.M)
    deps[n] = {m for m in refs if m.startswith("Vendor.")}
    if deps[n]-src.keys():
        raise SystemExit("Missing imports for " + n)
def run(module):
    f = src[module]
    log = work/(module+".log")
    with log.open("wb") as out:
        cmd = [lean,"-j2","--tstack=1048576","-o",str(f.with_suffix(".olean")),str(f)]
        p = subprocess.run(cmd,cwd=work,env=env,stdout=out,stderr=subprocess.STDOUT)
    if p.returncode or "sorryAx" in log.read_text() or not (work/f.with_suffix(".olean")).is_file():
        raise SystemExit("Failed " + str(log))
    return module
graph = TopologicalSorter(deps)
graph.prepare()
pending = set()
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while graph.is_active():
        pending.update(pool.submit(run,m) for m in graph.get_ready())
        completed, pending = wait(pending,return_when=FIRST_COMPLETED)
        for job in completed:
            n = job.result()
            graph.done(n)
            print("PASS",n,flush=True)
for name in ('External51','Wider51'):
    cmd = [lean,"-j2","-DautoImplicit=false","-DrelaxedAutoImplicit=false","--tstack=1048576",
           str(root/(name+".lean"))]
    r = subprocess.run(cmd,env=env,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (work/(name+".log")).write_text(r.stdout)
    if r.returncode or r.stdout != (root/("verification/"+name+".txt")).read_text():
        raise SystemExit("Check declarations and diagnostics in " + str(work/(name+".log")))
    print("PASS",name)
print("PASS 114 dependency modules and both BV applications")
