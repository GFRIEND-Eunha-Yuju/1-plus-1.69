# Public branch FinalBinders producer graph audit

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
