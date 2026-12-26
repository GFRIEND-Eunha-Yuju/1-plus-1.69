# R62 audit status for 1+1.699998

Date: 2026-12-26
Host: ZhangLabCQMU-3

## Verdict

The target `1+1.699998` is not unconditionally closed in Lean.
The current checked development proves a conditional endpoint. It does not
provide a theorem whose only mathematical premise is the permitted GRH
condition, and it does not provide a complete unconditional proof from
published results.

## Freshly checked additions

The following R62 files were compiled in the isolated worktree with Lean
4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and the pinned
Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

- `R62_Q01`: exact equivalence between the printed cutoff and a bounded
  eventual-uniformity producer
- `R62_Q02`: explicit tower facts and the proof that eventuality alone cannot
  bound an arbitrary cutoff by `E 7 14000`
- `R62_Q03`: first-branch bridge from the explicit balance inequality to
  `Sharp54.bill`
- `R62_Q04`: incidence and `midDebit` accounting bridge into `Sharp54.bill`
- `R62_Q05`: exact weighted producer required by the shifted branch, plus a
  scalar-interface obstruction
- `R62_Q06`: exact transpose and remainder form required by Q07
- `R62_Q07`: active-rank structural inclusion and the existing coarse bound
- `R62_Q08`: active-rank 3/4 support bridge and the numerical coefficient gap
- `R62_Q09`: corrected block and cross-incidence identities
- `R62_Q11`: stronger checkpoint interface and valid monotonicity direction
- `R62_Q15`: current R60 endpoint type and the explicit two-input conditional
  assembly
- `R62_Q16`: peer-review assumption ledger and safe checked interfaces
- `R62_Q17`: actual Base61 coupling into the rational LP interface
- `R62_Q18`: exact rational audit of all three `Pool60.sufficient` branches

Every listed fresh compile used only the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`. The source scan for the
listed files found no `sorry`, `admit`, custom `axiom`, `unsafe`,
`native_decide`, or `run_tac`.

## Remaining producers

The following statements remain without a genuine producer in the checked
source tree.

1. `forall N, threshold <= N -> Prefix54.Uniform N`, where
   `threshold = E 7 14000`.
2. `Sharp54.bill N - 5.3207547 * Third58.refund N <=
   60.91237722627 * H N`.
3. `Shift59.shiftedNet N 0.2945 <= 0.73315721247 * H N`.
4. `card (Base59.active N 3) + card (Base59.active N 4) <=
   0.58584621191 * H N`.
5. The exact weighted actual-prime remainder estimate consumed by Q05/Q06.
6. The explicit deduction bound needed by the stronger Checkpoint52 pooled
   estimate.
7. The unconditional existence of the trace packages that would produce
   `T17Data` and `F07Data`.

The checked R60 endpoint remains of the form

```lean
(hUniform : forall N, Even N -> threshold <= N -> Prefix54.Uniform N) ->
(hSufficient : forall N, Even N -> threshold <= N -> Pool60.sufficient N) ->
Statement312
```

The current code can prove `Joint.Pooled N 1.85744223` and a positive
Bonferroni witness after `Prefix54.Uniform N` and the relevant numerical
producer are supplied. It cannot generate those inputs from the allowed
premises.

## External-result policy

Published Bombieri--Vinogradov and Chen results were recorded as background.
Their exact weights, ranges, constants, and explicit cutoff do not match the
open project obligations. The current arXiv article, Zenodo packages,
GitHub repositories, pull requests, README files, old compiled objects,
and workflow tools are not used as mathematical premises.

This report is an audit update. It must not be cited as an unconditional
formalization of `1+1.699998`.
