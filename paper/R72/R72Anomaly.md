# R72A04/R72A06/R72A07 fresh-proof report

Shanghai time 2026-12-27. This module was built in the isolated lab3 worktree with Lean 4.36.0 and the pinned Mathlib closure.

## Fresh results

- `spill_minus_marked_nonneg` proves `0 <= Finish67.spill N - markedSpill N` from the existing subset chain.
- `actual_prime_overlap_net` performs the exact cancellation in the R71A04 actual-prime estimate and removes the duplicated marked-spill term.
- `target_of_overlap_budget` converts the resulting clean lower bound into the exact `3439258/10^12 * H_N` target when its explicit budget is supplied.
- `target_of_overlap_charge_budget` gives the equivalent condition before the cancellation.
- `charged_refund_nonneg` replays the R71A06 actual-refund positivity proof.

## Verification

```text
PASS R72Anomaly
```

The source has no `sorry`, `admit`, `native_decide`, or custom axiom. The printed axioms for all five declarations are exactly `propext`, `Classical.choice`, and `Quot.sound`.

Source SHA-256 is recorded in `sources.sha256`.
