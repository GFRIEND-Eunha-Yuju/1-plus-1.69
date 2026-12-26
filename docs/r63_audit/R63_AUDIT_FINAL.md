# R63 audit summary

Date: 2026-12-13

## Verified progress

`R63_Q21.lean` fresh-compiles under Lean 4.36.0 and proves an eventual result. There is a natural cutoff `T` such that every even `N >= T` satisfies `Joint.Pooled N 1.85744223`. After enlarging the cutoff by `max T threshold`, the same chain gives a `k` with a strictly positive `Bonferroni.lower` value.

The kernel-checked axioms reported for the new module are `propext`, `Classical.choice`, and `Quot.sound`.

## Fixed-threshold status

The module does not prove `T <= E 7 14000`. The original fixed-threshold `Statement312` remains open.

The R63 parallel audits found no unconditional producer for any of the following at the target constants.

- `Prefix54.Uniform` at `E 7 14000`
- one of the three `Pool60.sufficient` branches
- the exact shifted weighted remainder estimate
- the rank-3/rank-4 active-card estimate
- `T17Data` or `F07Data`
- the internal core used by `exact_article73`

The existing modules provide exact interfaces, conditional consumers, or eventual statements. They do not provide the missing fixed-threshold producer.

## Integrity boundary

No new `sorry`, `admit`, custom axiom, `unsafe`, `native_decide`, or `run_tac` was introduced. The eventual result is recorded separately from the fixed-threshold target.
