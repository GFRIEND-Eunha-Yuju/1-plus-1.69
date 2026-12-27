"""Check R66 through R69 records, or rebuild the article modules from R64 onward."""
import argparse
import sys
import concurrent.futures
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--build", type=Path, help="new empty directory, outside the sources")
parser.add_argument("--jobs", type=int, default=2)
parser.add_argument("--lean", default="lean")
args = parser.parse_args()

def require(ok, what):
    if not ok:
        raise SystemExit("FAIL " + str(what))

entries = [line.split("  ", 1) for line in (root / "sources.sha256").read_text().splitlines()]
require(len(entries) == len(set(r for _,r in entries)) == 65, "manifest")
require({p.relative_to(root).as_posix() for p in root.rglob("*.lean")} == {r for _,r in entries},
        "source inventory")
for h, name in entries:
    file = root / name
    require(not file.is_symlink() and sha256(file.read_bytes()).hexdigest() == h, name)
sources = {p.stem:p for p in root.glob("*.lean")}
needed = {name:set(re.findall(r"^import (\S+)", p.read_text(), re.M)) & sources.keys()
          for name,p in sources.items()}
seen = set()
def visit(name):
    if name not in seen:
        seen.add(name)
        for item in needed[name]:
            visit(item)
audits = ["Audit66","Audit67","Rows68","Dual69","Coupled69"]
for name in audits:
    visit(name)
require(len(seen)==len(sources)==65, "article import closure")
names = re.findall(r"^#print axioms (\S+)", "\n".join(sources[n].read_text() for n in audits), re.M)
require(len(names)==len(set(names))==520,"checked theorems")

def check(text):
    records = [line for line in text.splitlines() if line.startswith("'Article169.")]
    require(len(records)==len(names),"record count")
    for name,line in zip(names,records):
        require(line.startswith("'" + name + "' "),"record " + name)
        tail = line[len(name)+3:]
        if tail == "does not depend on any axioms":
            continue
        m = re.fullmatch(r"depends on axioms: \[(.+)\]",tail)
        require(m and set(m[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"},line)
    return records

archived = check((root/"declarations.txt").read_text())
print("Verified source inventory and 520 recorded axiom reports. The final counting theorem retains an analytic hypothesis.")
if not args.build:
    raise SystemExit(0)

out = args.build.resolve()
require(out != root and root not in out.parents,"choose an external build directory")
out.mkdir(parents=True,exist_ok=True)
require(not any(out.iterdir()),"use an empty build directory")
version = subprocess.check_output([args.lean,"--version"],text=True)
require("4.36.0" in version and "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version,version)
subprocess.run([sys.executable,"-B",str(root.parent/"R65/replay.py"),"--build",str(out),
                "--lean",args.lean,"--jobs",str(args.jobs)],check=True)
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join([str(out),env["LEAN_PATH"]])
def build(name):
    cmd = [args.lean,"-j2","-M32768","-DautoImplicit=false","-DrelaxedAutoImplicit=false",
           "--tstack=1048576","-o",str(out/(name+".olean")),name+".lean"]
    log = out / (name+".log")
    with log.open("w") as dest:
        result = subprocess.run(cmd,env=env,cwd=root,stdout=dest,stderr=subprocess.STDOUT)
    require(result.returncode==0,log)
    print("PASS",name,flush=True)
    return name
done=set()
with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while done!=seen:
        ready=sorted(k for k,v in needed.items() if k not in done and v<=done)
        require(ready,"dependency cycle")
        done.update(pool.map(build,ready))
combined = "\n".join((out/(n+".log")).read_text() for n in audits)
require(check(combined)==archived,"axiom replay")
print("PASS 65 new article modules and 520 axiom reports. The printed bound still has a hypothesis.")
