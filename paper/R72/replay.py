import argparse
import hashlib
import os
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('--lean', default='lean')
parser.add_argument('--build', type=Path, required=True)
args = parser.parse_args()
source = root / 'R72PooledMono.lean'
expected = (root / 'sources.sha256').read_text().strip().split('  ', 1)[0]
actual = hashlib.sha256(source.read_bytes()).hexdigest()
if actual != expected:
    raise SystemExit(f'FAIL source hash {actual}')
if not os.environ.get('LEAN_PATH'):
    raise SystemExit('FAIL set LEAN_PATH to the already-built R66/R65 dependency closure')
if args.build.exists() and any(args.build.iterdir()):
    raise SystemExit('FAIL build directory must be empty')
args.build.mkdir(parents=True, exist_ok=True)
env = os.environ.copy()
env['LEAN_PATH'] = str(args.build) + os.pathsep + env['LEAN_PATH']
version = subprocess.check_output([args.lean, '--version'], text=True)
if '4.36.0' not in version or '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' not in version:
    raise SystemExit(version)
log = args.build / 'R72PooledMono.log'
cmd = [args.lean, '-j2', '-M32768', '-DautoImplicit=false',
       '-DrelaxedAutoImplicit=false', '--tstack=1048576',
       '-o', str(args.build / 'R72PooledMono.olean'), str(source)]
with log.open('w') as handle:
    result = subprocess.run(cmd, cwd=root, env=env, stdout=handle,
                            stderr=subprocess.STDOUT)
if result.returncode:
    raise SystemExit(f'FAIL {log}')
text = log.read_text()
records = re.findall(r"'Article169\.R72PooledMono\.[^']+' depends on axioms: \[(.*?)\]", text)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
if not records:
    raise SystemExit('FAIL no axiom records')
for record in records:
    if set(record.split(', ')) - allowed:
        raise SystemExit(f'FAIL axiom record {record}')
print('PASS R72PooledMono source, sign audit, threshold audit, and axiom audit')
