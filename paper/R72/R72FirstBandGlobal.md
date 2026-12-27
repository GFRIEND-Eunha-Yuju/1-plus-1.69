# First-band globalisation bridge

`R71A20.single_bonferroni` gives a pointwise lower bound for the actual clean first-band singleton set `Base59.single`.

This module adds the verified inclusion

```text
Base59.single N ⊆ V20.survivors N
```

and proves, for every sufficiently large even `N`,

```text
0.6075022 * H N - 34 * totalErr N - 792 * H N / 10^150
  < ((V20.survivors N).card : ℝ).
```

It also exposes the exact bridge to the pooled target. If the complement budget satisfies

```text
(R - 18 * b170) * H N + V20.budget N ≤
  18 * ((V20.survivors N \ Base59.single N).card : ℝ) +
  18 * (0.6075022 * H N - 34 * totalErr N - 792 * H N / 10^150),
```

then `V20.pooled_of_budget` yields `Joint.Pooled N b170`.
The eventual version is included as `eventual_pooled_from_first_band_budget`.

The complement budget inequality remains an open obligation. The local survivor lower bound by itself does not control `V20.budget` or the signed correction on the complement, so this module does not claim unconditional `Joint.Pooled N 1.699998`.

Fresh kernel replay on lab3 used Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, with the pinned Mathlib closure. The source module and an audit module both passed. The audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
