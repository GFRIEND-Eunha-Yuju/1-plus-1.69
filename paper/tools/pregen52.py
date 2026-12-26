"""Optional compatibility check for the presieved linear lower and upper bounds.
Run after route52.py. The source argument must point to a matching original
Lean directory containing GoldbachBelowTwo. Only source text is copied.
"""
from pathlib import Path
from hashlib import sha256
from graphlib import TopologicalSorter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import argparse, os, re, shutil, subprocess

root = Path(__file__).resolve().parents[1]
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("source",type=Path)
ap.add_argument("route",type=Path)
ap.add_argument("work",type=Path)
ap.add_argument("--jobs",type=int,default=4,choices=range(1,33))
args = ap.parse_args()
work = args.work.resolve()
route = args.route.resolve()
work.mkdir(parents=True)
lean = shutil.which("lean")
if not lean or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in subprocess.check_output([lean,"--version"],text=True):
    raise SystemExit("Lean 4.36.0 required")
paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work),str(route)]+paths))
for n in ("Mertens52","Density52","Tower52"):
    if not (route/"Route52"/(n+".olean")).is_file():
        raise SystemExit("Build route52 first")
src = {}
for row in (root/"verification/linear52.sha256").read_text().splitlines():
    h,name = row.split("  ",1)
    if not re.fullmatch(r"GoldbachBelowTwo/[\w/]+\.lean",name):
        raise SystemExit("Unexpected path")
    data = (args.source/name).read_bytes()
    if sha256(data).hexdigest() != h:
        raise SystemExit("Source mismatch "+name)
    (work/name).parent.mkdir(parents=True,exist_ok=True)
    (work/name).write_bytes(data)
    src[name[:-5].replace("/",".")] = Path(name)
if len(src) != 85:
    raise SystemExit("Unexpected source count")
src["PreGen52"] = Path("PreGen52.lean")
shutil.copyfile(root/"PreGen52.lean",work/"PreGen52.lean")
deps = {}
for n,p in src.items():
    refs = re.findall(r"^(?:(?:public|meta|private) )*import +([\w.]+)",(work/p).read_text(),re.M)
    deps[n] = set(refs) & src.keys()
    if any(m.startswith("GoldbachBelowTwo.") and m not in src for m in refs):
        raise SystemExit("Missing import for "+n)

def run(n):
    p = src[n]
    log = work/(n+".log")
    cmd = [lean,"-j2","-M32768","-DautoImplicit=false","-DrelaxedAutoImplicit=false","--tstack=1048576"]
    if n != "PreGen52":
        cmd += ["-DmaxSynthPendingDepth=3","-DmaxHeartbeats=4000000","-Dpp.unicode.fun=true"]
    cmd += ["-o",str(p.with_suffix(".olean")),str(p)]
    with log.open("wb") as out:
        r = subprocess.run(cmd,cwd=work,env=env,stdout=out,stderr=subprocess.STDOUT)
    txt = log.read_text()
    if r.returncode or "sorryAx" in txt or not (work/p.with_suffix(".olean")).is_file():
        raise SystemExit("Failed "+str(log))
    if n == "PreGen52":
        recorded = root/"verification/PreGen52.txt"
        if recorded.is_file() and txt != recorded.read_text():
            raise SystemExit("Unexpected output "+str(log))
        for decl in ("condition","lower","upper"):
            if "'Article169.PreGen52."+decl+"' depends on axioms: [propext, Classical.choice, Quot.sound]" not in txt:
                raise SystemExit("Unexpected axioms "+decl)
    return n
graph = TopologicalSorter(deps)
graph.prepare()
pending = set()
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while graph.is_active():
        pending.update(pool.submit(run,n) for n in graph.get_ready())
        finished,pending = wait(pending,return_when=FIRST_COMPLETED)
        for job in finished:
            n = job.result()
            graph.done(n)
            print("PASS",n,flush=True)
objects = sorted(p.with_suffix(".olean") for p in src.values())
(work/"linearObjects52.sha256").write_text("".join(sha256((work/p).read_bytes()).hexdigest()+"  "+str(p)+"\n" for p in objects))
print("PASS",len(src),"modules")

