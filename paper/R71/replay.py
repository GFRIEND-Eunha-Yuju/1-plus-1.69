"""Replay the R70/R71 analytic-estimate snapshot."""
import argparse, concurrent.futures, os, re, subprocess, sys
from hashlib import sha256
from pathlib import Path
root=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument("--build",type=Path)
p.add_argument("--lean",default="lean")
p.add_argument("--jobs",type=int,default=2)
a=p.parse_args()
def req(x,s):
    if not x: raise SystemExit("FAIL "+str(s))
entries=[line.split("  ",1) for line in (root/"sources.sha256").read_text().splitlines()]
req(entries and len(entries)==len(set(n for _,n in entries)),"manifest")
req({p.name for p in root.glob("*.lean")}=={n for _,n in entries},"source inventory")
for h,n in entries:req(sha256((root/n).read_bytes()).hexdigest()==h,n)
sources={p.stem:p for p in root.glob("*.lean")}
needed={n:set(re.findall(r"^import (\S+)",p.read_text(),re.M)) & sources.keys() for n,p in sources.items()}
seen=set()
def visit(n):
    if n not in seen:
        seen.add(n)
        for d in needed[n]: visit(d)
visit("Audit71")
req(seen==set(sources),"import closure")
names=re.findall(r"^#print axioms (\S+)",(root/"Audit71.lean").read_text(),re.M)
req(names and len(names)==len(set(names)),"audit names")
def check(text):
    records=[line for line in text.splitlines() if line.startswith("'Article169.")]
    req(len(records)==len(names),"record count")
    for n,line in zip(names,records):
        req(line.startswith("'"+n+"' "),"record "+n)
        tail=line[len(n)+3:]
        if tail=="does not depend on any axioms": continue
        m=re.fullmatch(r"depends on axioms: \[(.+)\]",tail)
        req(m and set(m[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"},line)
    return records
check((root/"declarations.txt").read_text())
print("PASS manifest and recorded R71 axioms",len(names),flush=True)
if not a.build: sys.exit(0)
os.environ.setdefault("LEAN_PATH","")
out=a.build.resolve()
req(out!=root and root not in out.parents,"external build")
out.mkdir(parents=True,exist_ok=True)
req(not any(out.iterdir()),"empty build")
ver=subprocess.check_output([a.lean,"--version"],text=True)
req("4.36.0" in ver and "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in ver,ver)
env=os.environ.copy()
req(env.get("LEAN_PATH",""),"set LEAN_PATH to the already-built R66/R65 dependency closure")
env["LEAN_PATH"]=os.pathsep.join([str(out),env["LEAN_PATH"]])
def build(n):
    log=out/(n+".log")
    cmd=[a.lean,"-j2","-M32768","-DautoImplicit=false","-DrelaxedAutoImplicit=false","--tstack=1048576","-o",str(out/(n+".olean")),n+".lean"]
    with log.open("w") as f: r=subprocess.run(cmd,cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT)
    req(r.returncode==0,log)
    print("PASS",n,flush=True)
    return n
done=set()
while done!=seen:
    ready=sorted(n for n in seen-done if needed[n]<=done)
    req(ready,"dependency cycle")
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool: done.update(pool.map(build,ready))
auditlog=(out/"Audit71.log").read_text()
check(auditlog)
print("PASS R71 source replay and axiom audit",len(seen),flush=True)
