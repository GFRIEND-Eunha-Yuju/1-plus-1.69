"""Audit the complete R72 source manifest and replay the single R72 theorem artifact.

The other R72 files are recorded auxiliary snapshots. They are included in the
manifest and hash audit, while their individual fresh-build logs remain separate.
"""
import argparse
import hashlib
import os
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--build", type=Path)
parser.add_argument("--lean", default="lean")
args = parser.parse_args()

entries = {}
for raw in (root / "sources.sha256").read_text().splitlines():
    h, name = raw.split("  ", 1)
    if name in entries:
        raise SystemExit(f"FAIL duplicate manifest entry {name}")
    entries[name] = h
actual = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
          for p in root.glob("*.lean")}
if set(entries) != set(actual):
    raise SystemExit(
        f"FAIL source inventory missing={sorted(set(entries)-set(actual))} "
        f"extra={sorted(set(actual)-set(entries))}")
for name, expected in entries.items():
    if actual[name] != expected:
        raise SystemExit(f"FAIL source hash {name}")
print(f"PASS R72 source manifest and hashes {len(actual)}", flush=True)

if args.build is None:
    raise SystemExit(0)
if not os.environ.get("LEAN_PATH"):
    raise SystemExit("FAIL set LEAN_PATH to the already-built R66/R65 dependency closure")
if args.build.exists() and any(args.build.iterdir()):
    raise SystemExit("FAIL build directory must be empty")
args.build.mkdir(parents=True, exist_ok=True)
version = subprocess.check_output([args.lean, "--version"], text=True)
if "4.36.0" not in version or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version:
    raise SystemExit(version)
env = os.environ.copy()
env["LEAN_PATH"] = str(args.build) + os.pathsep + env["LEAN_PATH"]

source = root / "R72PooledMono.lean"
log = args.build / "R72PooledMono.log"
cmd = [args.lean, "-j2", "-M32768", "-DautoImplicit=false",
       "-DrelaxedAutoImplicit=false", "--tstack=1048576",
       "-o", str(args.build / "R72PooledMono.olean"), str(source)]
with log.open("w") as handle:
    result = subprocess.run(cmd, cwd=root, env=env, stdout=handle,
                            stderr=subprocess.STDOUT)
if result.returncode:
    raise SystemExit(f"FAIL {log}")
text = log.read_text()
records = re.findall(
    r"'Article169\.R72PooledMono\.[^']+' depends on axioms: \[(.*?)\]",
    text)
allowed = {"propext", "Classical.choice", "Quot.sound"}
if not records:
    raise SystemExit("FAIL no R72PooledMono axiom records")
for record in records:
    if set(record.split(", ")) - allowed:
        raise SystemExit(f"FAIL axiom record {record}")
print("PASS R72PooledMono fresh source and axiom audit", flush=True)
