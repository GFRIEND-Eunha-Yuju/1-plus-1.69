# Public branch FinalBinders producer graph audit

## Joint producer update, 2026-12-27

**The new source produces a stronger pooled bound. The public graph still
has no new proof of `Joint46` or of the unconditional count.** This update
compares the previous report commit `8426be8` with `r63-q13-audit` at
`dffba38c9e99fb84d319df2e726462a13b44fee2`. Only two Lean files changed.

| Commit | Declaration | Inputs and result |
| --- | --- | --- |
| `dffba38` | [pooled_sharper](R73PooledSharperAudit.lean#L35-L43) | Takes `threshold ≤ N`, `Even N` and `Prefix54.Uniform N`. Constructs a Bonferroni witness for `Joint.Pooled N 1.710906694`. |
| `a920ee1` | [target_er_1p699998_of_rowFee](../R73_ROWFEE_AUDIT/R73PooledToDBridgeRowFee.lean#L56-L63) | Takes `threshold ≤ N` and `Budget64.rowFee N ≤ 1.699998`. The latter is equivalent to the desired pooled bound by [exact_rows](../R64/Budget64.lean#L20-L32). The [replay status](../R73_ROWFEE_AUDIT/STATUS.md) remains open. |

The default branch `main` at `a49ac737534bda1c7f09c159f3458b310e85e772`
diverged at `b7a4ea8`. Its two later commits touch only `g2rate/`.
[The threshold adapter](https://github.com/GFRIEND-Eunha-Yuju/1-plus-1.69/blob/a49ac737534bda1c7f09c159f3458b310e85e772/g2rate/G2RateThreshold73.lean)
still takes `hM` and `hPrice`. It supplies no new Joint proof.

### What the improvement buys

[sharp_sum_lower](R73PooledSharperAudit.lean#L20-L33) combines
[R70A06.sieve](../R71/R70A06.lean#L552-L559),
[R71A10.explicit_sharp](../R71/R71A10.lean#L37-L38) and
`Band55.small_error`. It gives `S N > 63.55007878819 * H N` for
[the full sum S](../R64/Budget64.lean#L14-L18).
[Prefix54.eventual](../Route54/Prefix54.lean#L116-L119) supplies the uniformity
input for sufficiently large N, following [Strong66.eventual](../R66/Strong66.lean#L57-L62).
Its quantifier leaves the starting point unspecified. That composition alone
cannot certify every even N starting at [E 7 14000](../Article169/Signed.lean#L17-L19).

The optional specialization `er = 1.699998` requires a smaller error by
`0.010908694`. [Monotonicity](../R72/R72PooledMono.lean#L15-L25) only
allows increasing the error. With [R](../Article169/Signed.lean#L12), the
gap between the **stated lower coefficients** is exactly

```text
(R - 18 * 1.699998) - 63.55007878819
= 137449537183429880849833 / 700000000000000000000000
= 0.19635648169061411549…
```

This compares bounds, leaving the actual sum unknown. Multiplying the
rounded error difference by 18 gives `0.196356492`, a slightly larger gap.

[Joint46](../Article169.lean#L120-L140) quantifies over `er, ea, eb` for
each even N. The exponent [b170](../Article169/Basic.lean#L23) stays
`349999/500000` throughout. [Joint.from_groups](../Article169/Joint.lean#L164-L174)
also needs `Joint.Groups N ea`, `Pricing.Upper N eb`, `ea ≥ 10⁻⁹⁸` and
`er + ea + eb + 10⁻⁹⁸ ≤ 1/25000`. Fixing `er = 1.710906694` forces
`eb ≤ -1.710866694 - 2·10⁻⁹⁸` on that route. The sharper lemma supplies
neither this pricing estimate nor the groups bound. A direct way to test
a future joint proof is [Budget64.exact_joint](../R64/Budget64.lean#L48-L62),
which requires `Test N` across the full stated range.

### Source graph at dffba38

The index covers 2,977 tracked Lean files. Both new modules have **zero
direct importers**. No other tracked Lean file mentions `pooled_sharper`
or `1.710906694`. The sharper module reaches 689 tracked files including
itself. The row-fee module reaches 606. Both traversals stop at the same
four project imports without a matching tracked Lean path.

| Example import site | Unresolved module |
| --- | --- |
| [L02.lean, line 3](../Route55/L02.lean#L3) | `GoldbachBelowTwo.Sieve.Linear.BuchstabSeries.EulerMascheroniIntegral` |
| [L19.lean, line 1](../Route55/L19.lean#L1) | `GoldbachBelowTwo.Sieve.BuchstabFunctions.Monotonicity` |
| [PreGen52.lean, line 2](../PreGen52.lean#L2) | `GoldbachBelowTwo.Lower170.Wire.AllRows.PresieveLower` |
| [Wider51.lean, line 2](../Wider51.lean#L2) | `Vendor.GoldbachLean.LeanLab.PNTPort.BVMax.Uncond` |

The separate [MassRoot64](../R64/legacy/MassRoot64.lean#L1-L20) traversal
reaches two tracked files and stops at 19 project imports, including
`RootFinalCond`. Neither new file supplies the legacy binders.

The archived sharper source matches the public file, SHA-256
`7c846a6790012367aecead6da2297a8da611d6edf69aa9df8326b6d8157ac20d`.
The existing [target replay](R73PooledSharperAudit.md#L110-L130) used
compiled imports. This update checked source wiring and the existing log.
A clean dependency rebuild remains unverified.

<details>
<summary>Reproduce the tracked import graph from the repository root</summary>

The scan matches import lines against full module path suffixes, accepts
only unique matches, and treats standard library packages separately.
It measures candidate source paths. Lean search paths and proof terms
require independent checks. The [earlier script](public_branch_producer_graph.py) covers
a different set of legacy candidates.

```python
from collections import defaultdict
from subprocess import check_output
v = 'dffba38c9e99fb84d319df2e726462a13b44fee2'
paths = check_output(['git','ls-tree','-r','--name-only',v],text=True).splitlines()
lines = check_output(['git','grep','-nE','^[[:space:]]*((public|private|meta|protected)[[:space:]]+)*import[[:space:]]+',v,'--','*.lean'],text=True).splitlines()
mods,edges = defaultdict(list),defaultdict(set)
for path in paths:
    if path.endswith('.lean'):
        parts = path[:-5].split('/')
        for i in range(len(parts)):
            mods['.'.join(parts[i:])].append(path)
for line in lines:
    _,path,_,src = line.split(':',3)
    for m in src.split('import',1)[1].split('--')[0].split('/-')[0].split():
        if m not in {'all','private','public','meta'}:
            edges[path].add(m)
ext = set('Mathlib Init Lean Std Aesop Batteries Qq Plausible Lake ProofWidgets ImportGraph'.split())
for name in ['R73PooledSharperAudit','R73PooledToDBridgeRowFee','MassRoot64']:
    [root] = mods[name]
    users = {p for p in edges for m in edges[p] if root in mods[m]}
    todo,seen,missing = [root],set(),set()
    while todo:
        p = todo.pop()
        if p in seen: continue
        seen.add(p)
        for m in edges[p]:
            if m.split('.')[0] in ext: continue
            assert len(mods[m]) <= 1, (p,m,mods[m])
            if mods[m]: todo.extend(mods[m])
            else: missing.add(m)
    print(name,len(users),len(seen),sorted(missing))
```

```sh
v=dffba38c9e99fb84d319df2e726462a13b44fee2
git diff --name-status 8426be8 "$v" -- '*.lean'
git grep -nE 'pooled_sharper|1\.710906694|Joint46|Budget64\.Test' "$v" -- '*.lean'
```

</details>

---

## Earlier FinalBinders audit

Branch `r63-q13-audit`, HEAD `74c9077443b86c69977ecc741066d9ef0c826fa5`.

## Root boundary

The tracked root adapter is `paper/R64/legacy/MassRoot64.lean`. Its first import
is `RootFinalCond`, which has no tracked source in this branch. The source-level
edge therefore terminates at `EXTERNAL_MISSING` before any root theorem can be
replayed. The adapter itself takes `FinalBinders.G4Stages`, `G2Rate`, `Rows`,
`Repl46`, `Repl04`, and `Repl24` as explicit arguments. Its separate G2Mass
assembly imports `ReplacementAssembly` and 17 `MassPartG*` modules, which are
also external to this public tree.

## Candidate paths

### G4Stages

`G4ProducerABI -> StageAssembly -> StageCredit` is a real source path, but it
ends in a conditional theorem.

```lean
g4_stage_inputs_of_reference_bounds
  (hBase : I0Real ≤ 7)
  (hZero : G4StageZeroBound)
  (hFirstFour : G4FirstFourBounds) :
  StageInputsPZA4Even ...
```

The target `FinalBinders.G4Stages` uses `G4FreeWitness.rank7Rounded`. The public
candidate uses `g4StageCredit`. `G4StagesMismatchAudit.lean` proves that these
credit functions differ at `k = 3` by
`3519369241902 / 10^15`. There is no exact `G4Stages` declaration or producer
in the branch.

### Rows

`RowsWeightedFast8Audit -> RowsFast8BudgetCore` is a real arithmetic path.
`RowsFast8From190` defines `assembleRows170PremisesEv`, but its constructor
requires a `Rows170Certificate190` containing all of the following.

```text
MertensRSPremise
TransferPPStatement deepColumn
RowIntegralCert
Rows170PPRealization ...
```

No tracked file constructs this certificate. `rowsFast8_budget_of_rows190_bounds`
also requires an existing `Rows170PremisesEv`, rough bound, pointwise row bounds,
and replacement-error bounds. It is an implication, so it cannot serve as a
`Rows` producer.

### Repl46, Repl04, Repl24

There is no tracked `hreplAt`, `FinalBinders.Repl46`, `FinalBinders.Repl04`, or
`FinalBinders.Repl24` producer. `R72Repl46NoCredit.lean` proves that zero or
nonpositive credit cannot satisfy the replacement envelope. `R73A04ProducerAudit`
proves target short-count bounds only under explicit `hbudget` hypotheses.
Neither file constructs a replacement theorem consumed by the root.

### G2Rate and G2Mass

There is no tracked `PooledCT4RateEv` or `PooledG2MassEv` producer. The legacy
`G2MassAssembleNoTac` theorem has conclusion `FinalBinders.G2Mass`, but its
source-level imports `ReplacementAssembly` and 17 `MassPartG*` modules are
unresolved in the public tree. It cannot close the root from this branch alone.

## Verdict

```text
G4Stages: OPEN, conditional reference assembly plus credit mismatch
G2Rate:   OPEN, no target producer
G2Mass:   conditional adapter with external unresolved imports
Rows:     OPEN, certificate constructor only
Repl46:   OPEN, obstruction/budget lemmas only
Repl04:   OPEN, no producer
Repl24:   OPEN, no producer
ROOT:     no tracked RootFinalCond, import closure breaks immediately
```

The new public files are genuine audit components. Their import graph does not
supply a complete `FinalBinders` package, so no unconditional root claim is
supported by this branch.
