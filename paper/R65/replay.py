"""Check R65 records, or run a clean R64 + R65 incremental build."""
from pathlib import Path
import argparse
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--build", type=Path)
parser.add_argument("--jobs", type=int, default=2)
parser.add_argument("--lean", default="lean")
args = parser.parse_args()

def require(ok, what):
    if not ok:
        raise SystemExit("FAIL " + str(what))

modules = ["Credit65", "Exact65", "Ledger65", "Bridge65", "Audit65"]
require({p.stem for p in root.rglob("*.lean")} == set(modules), "R65 source list")
names = re.findall(r"^#print axioms (\S+)", (root / "Audit65.lean").read_text(), re.M)
rows = (root / "declarations.txt").read_text().splitlines()
require(len(set(names)) == len(names) == len(rows) == 28, "R65 declarations")
for name,line in zip(names,rows):
    require(line.startswith("'" + name + "' "),name)
    tail = line[len(name)+3:]
    if tail == "does not depend on any axioms":
        continue
    m = re.fullmatch(r"depends on axioms: \[(.+)\]",tail)
    require(m and set(m[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"},line)
print("Verified 28 recorded R65 axiom reports. The pointwise payment bound remains open.")
if not args.build:
    raise SystemExit(0)

out = args.build.resolve()
require(out != root and root not in out.parents, "choose an external build directory")
subprocess.run([sys.executable, "-B", str(root.parent/"R64/replay.py"), "--build", str(out),
                "--lean", args.lean, "--jobs", str(args.jobs)], check=True)
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join([str(out),env["LEAN_PATH"]])
for name in modules:
    cmd = [args.lean,"-j2","-M32768","-DautoImplicit=false","-DrelaxedAutoImplicit=false",
           "--tstack=1048576","-o",str(out/(name+".olean")),name+".lean"]
    log = out / (name+".log")
    with log.open("w") as dest:
        result = subprocess.run(cmd,env=env,cwd=root,stdout=dest,stderr=subprocess.STDOUT)
    require(result.returncode == 0,log)
    print("PASS",name,flush=True)
require((out/"Audit65.log").read_text().splitlines()==rows,"R65 axiom replay")
print("PASS 31 article modules and 224 axiom reports across R64 and R65.")
