"""Replay mixed moments and fully signed estimates after rows59.py.
From paper/ run
    lake env python3 tools/rows60.py BV_WORK ROUTE_WORK LINEAR_WORK SIGNED_WORK PREVIOUS_WORK POSITIVE_WORK BALANCE_WORK ANCHOR_WORK THIRD_WORK SHIFT_WORK NEW_WORK --jobs 4
"""
from pathlib import Path
from hashlib import sha256
from graphlib import TopologicalSorter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import argparse, os, re, shutil, subprocess

root = Path(__file__).resolve().parents[1]
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("bv", type=Path)
ap.add_argument("route", type=Path)
ap.add_argument("linear", type=Path)
ap.add_argument("signed", type=Path)
ap.add_argument("previous", type=Path)
ap.add_argument("positive", type=Path)
ap.add_argument("balance", type=Path)
ap.add_argument("anchor",type=Path)
ap.add_argument("third", type=Path)
ap.add_argument("shift", type=Path)
ap.add_argument("work", type=Path)
ap.add_argument("--jobs", type=int, default=4, choices=range(1,33))
args = ap.parse_args()
work = args.work.resolve()
bv = args.bv.resolve()
work.mkdir(parents=True)
lean = shutil.which("lean")
if not lean or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in subprocess.check_output([lean,"--version"],text=True):
    raise SystemExit("Lean 4.36.0 required")
paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work),str(args.shift.resolve()),str(args.third.resolve()),str(args.anchor.resolve()),str(args.balance.resolve()),str(args.positive.resolve()),str(args.previous.resolve()),str(args.signed.resolve()),str(args.route.resolve()),str(args.linear.resolve()),str(bv)]+paths))
def verified(base, name):
    for row in (root/("verification/"+name+".sha256")).read_text().splitlines():
        h,rel = row.split("  ",1)
        if Path(rel).is_absolute() or ".." in Path(rel).parts or not rel.endswith(".lean"):
            raise SystemExit("Unexpected module name")
        data = (base/rel).read_bytes()
        if sha256(data).hexdigest() != h:
            raise SystemExit("Source mismatch "+rel)
        yield Path(rel),data

for p,_ in verified(bv,"sx51"):
    if not (bv/p.with_suffix(".olean")).is_file():
        raise SystemExit("Missing BV import "+str(p))
for directory,manifest in [(args.route,"objects52"),(args.linear,"linearObjects52"),(args.signed,"objects53"),(args.previous,"objects54"),(args.positive,"objects55"),(args.balance,"objects56"),(args.anchor,"objects57"),(args.third,"objects58"),(args.shift,"objects59")]:
    for row in (root/("verification/"+manifest+".sha256")).read_text().splitlines():
        _,rel = row.split("  ",1)
        if not (directory/rel).is_file():
            raise SystemExit("Missing dependency "+rel)
src = {}
for p,data in verified(root,"rows60"):
    (work/p).parent.mkdir(parents=True,exist_ok=True)
    (work/p).write_bytes(data)
    src[str(p.with_suffix("")).replace("/",".")] = p
if set(src.values()) != {Path("Check60.lean")} | {
        f.relative_to(root) for f in (root/"Route60").glob("*.lean")}:
    raise SystemExit("Incomplete manifest")
deps = {}
for n,p in src.items():
    refs = re.findall(r"^(?:(?:public|meta|private) )*import +([\w.]+)",(work/p).read_text(),re.M)
    deps[n] = set(refs) & src.keys()
    if any(m.startswith("Route60.") and m not in src for m in refs):
        raise SystemExit("Missing import for "+n)

def run(n):
    p = src[n]
    log = work/(n+".log")
    cmd = [lean,"-j2","-M32768","-DautoImplicit=false","-DrelaxedAutoImplicit=false",
           "--tstack=1048576","-o",str(p.with_suffix(".olean")),str(p)]
    with log.open("wb") as out:
        r = subprocess.run(cmd,cwd=work,env=env,stdout=out,stderr=subprocess.STDOUT)
    txt = log.read_text()
    if r.returncode or re.search(r"sorryAx|warning:|error:",txt) or not (work/p.with_suffix(".olean")).is_file():
        raise SystemExit("Failed "+str(log))
    if n == "Check60":
        recorded = root/("verification/"+n+".txt")
        if recorded.is_file() and txt != recorded.read_text():
            raise SystemExit("Unexpected output "+str(log))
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
(work/"objects60.sha256").write_text("".join(sha256((work/p).read_bytes()).hexdigest()+"  "+str(p)+"\n" for p in objects))
print("PASS",len(src),"modules")

