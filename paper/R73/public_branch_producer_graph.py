#!/usr/bin/env python3
from pathlib import Path
import re, subprocess

ROOT = Path('/Users/joshua/Documents/Codex/2026-12-12/b/publish_1p69.A1YzwB')
tracked = subprocess.check_output(['git', '-C', str(ROOT), 'ls-files', '*.lean'], text=True).splitlines()
by_stem = {}
for name in tracked:
    by_stem.setdefault(Path(name).stem, []).append(name)

def imports(path):
    return [m.group(1) for line in (ROOT / path).read_text(errors='replace').splitlines()
            if (m := re.match(r'\s*import\s+(\S+)', line))]

def resolve(module):
    xs = by_stem.get(module.split('.')[-1], [])
    return xs if xs else ['EXTERNAL_MISSING']

candidates = [
    'paper/R73/G4Stages/StageAssembly.lean',
    'paper/R73/G4Stages/G4ProducerABI.lean',
    'paper/R73/G4Stages/G4StagesMismatchAudit.lean',
    'paper/R73/rows/RowsFast8From190.lean',
    'paper/R73/rows/RowsFast8BudgetCore.lean',
    'paper/R73/rows/RowsWeightedFast8Audit.lean',
    'paper/R73/R73A04ProducerAudit.lean',
    'paper/R73/CorrectedLedgerAssembly73.lean',
    'paper/R72/R72Repl46NoCredit.lean',
    'paper/R64/legacy/G2MassAssembleNoTac.lean',
    'paper/R64/legacy/MassRoot64.lean',
]
print('HEAD', subprocess.check_output(['git', '-C', str(ROOT), 'rev-parse', 'HEAD'], text=True).strip())
for path in candidates:
    print(path)
    for module in imports(path):
        print(' ', module, '=>', ','.join(resolve(module)))
