#!/usr/bin/env python3
"""Rebuild all local modules against prepared project dependencies."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import hashlib
import os
import re
import subprocess

root = Path(__file__).resolve().parent
os.chdir(root)
build = Path(os.environ["BUILD"]).resolve()
build.mkdir(parents=True, exist_ok=True)
if any(build.iterdir()):
    raise SystemExit("BUILD must be empty")
if not os.environ.get("LEAN_PATH"):
    raise SystemExit("Provide the upstream object directories on LEAN_PATH")
workers = int(os.getenv("JOBS", "3"))
if workers < 1:
    raise SystemExit("JOBS must be positive")
for row in Path("SHA256SUMS").read_text().splitlines():
    want, file = row.split(maxsplit=1)
    if hashlib.sha256(Path(file).read_bytes()).hexdigest() != want:
        raise SystemExit(f"Source mismatch in {file}")
version = subprocess.check_output(["lean", "--version"], text=True)
print(version, flush=True)
if "4.36.0" not in version or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version:
    raise SystemExit("Unexpected Lean toolchain")
files = {p.stem: p for p in root.glob("*.lean") if p.stem != "Trace75"}
extra = {'R66A17': 'R66/R66A17.lean', 'R66A20': 'R66/R66A20.lean', 'R70A10': 'R71/R70A10.lean', 'R70A11': 'R71/R70A11.lean', 'R71A06': 'R71/R71A06.lean', 'R71A15': 'R71/R71A15.lean'}
for name, relative in extra.items():
    files[name] = root.parents[1] / relative
deps = {}
for name, path in files.items():
    data = path.read_text()
    if re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe)\b", data):
        raise SystemExit(f"Disallowed token in {name}")
    deps[name] = set(re.findall(r"^import\s+(\S+)", data, re.M)) & files.keys()
os.environ["LEAN_PATH"] = str(build) + os.pathsep + os.environ["LEAN_PATH"]

def compile_module(name):
    dst = build / (name + ".olean")
    log = build / (name + ".log")
    cmd = ["lean", "-j2", "-M32768", "-DautoImplicit=false",
           "-DrelaxedAutoImplicit=false", "--tstack=1048576",
           "-R", str(files[name].parent), "-o", str(dst), str(files[name])]
    with log.open("wb") as f:
        proc = subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT)
    output = log.read_text()
    if proc.returncode or not dst.is_file() or re.search(
        r"\b(sorry|sorryAx|admit)\b|error:", output
    ):
        raise SystemExit(f"Failed {name}, see {log}")
    print(f"PASS {name}", flush=True)

todo, done, active = set(files), set(), {}
with ThreadPoolExecutor(max_workers=workers) as pool:
    while todo or active:
        for name in sorted(todo.copy()):
            if deps[name] <= done:
                todo.remove(name)
                active[pool.submit(compile_module, name)] = name
        if not active:
            raise SystemExit(f"Dependency cycle in {sorted(todo)}")
        for f in wait(active, return_when=FIRST_COMPLETED).done:
            f.result()
            done.add(active.pop(f))
report = (build / "Audit75.log").read_text()
actual = [s for s in report.splitlines() if s.startswith("'Article169.")]
if not actual or actual != Path("declarations.txt").read_text().splitlines():
    raise SystemExit("Axiom report mismatch")
for row in actual:
    if "does not depend on any axioms" in row:
        continue
    match = re.fullmatch(r"'.+' depends on axioms: \[(.*)\]", row)
    if not match or set(match[1].split(", ")) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(f"Unexpected axiom report {row}")
print(f"PASS {len(done)} modules, {len(actual)} public theorem checks")

