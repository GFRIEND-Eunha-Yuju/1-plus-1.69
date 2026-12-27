# R72 anomaly and overlap ledger

This directory contains a fresh Lean 4.36.0 proof module built on the R71 actual-prime estimates.

The theorem `Article169.R72Anomaly.actual_prime_overlap_net` removes the marked-spill bookkeeping term using the certified inclusions `markedSpill <= outside <= Finish67.spill`. It yields the clean lower bound

```text
0.61310720108111 H_N - 197.814903 E_N - independent_N
  + (589/1698) lowHits_N + surplusSum_N < D_(0.699998)(N)
```

The module also exposes the exact target budget needed by this route in `target_of_overlap_budget` and `target_of_overlap_charge_budget`.

This is a verified progress module. It does not claim that either budget has been proved. The unconditional `1+1.699998` theorem remains open. The R71A06 charged refund is proved nonnegative and remains bounded by its fresh `charged_actual_bound` estimate. The R71A07 first-fee argument still uses the full `Charge55.totalErr` budget.

Build command on the pinned lab3 environment

```text
bash dev66 R72Anomaly
```

The module uses only `propext`, `Classical.choice`, and `Quot.sound` in its axiom report.
