# R72 `Joint.Pooled` monotonicity and threshold audit

This snapshot isolates the parameter logic around `Article169.Joint.Pooled`.
It was compiled with Lean 4.36.0 using the pinned R66/R65 dependency closure.

The definition has the form

```lean
(R - 18 * er) * H N ≤ lower N ordinary k (Joint.combined N)
```

For `H N ≥ 0`, increasing `er` weakens the required lower bound. The verified theorem
`pooled_mono` therefore maps a proof at `e_lo` to a proof at `e_hi` when
`e_lo ≤ e_hi`. In particular, a proof at `1.699998` implies the existing statement
at `1.710929119554`. The reverse implication is unavailable from monotonicity.

The exact coefficient gap is

```text
(R - 18 * 1.699998) - (R - 18 * 1.710929119554)
  = 0.196760151972.
```

The current lower estimate is `63.549675117915 * H N`, while the target coefficient is
`63.746435269880614...`. A rounded sufficient interface is
`63.746435269887 * H N ≤ sumAP ...`. The theorem `pooled_of_target_sum` closes
`Joint.Pooled N 1.699998` from that interface. The theorem
`pooled_eventually_of_target_sum` preserves the same explicit threshold
`threshold = E 7 14000`.

This is a verified interface and sign audit. It does not claim that the missing target
sum estimate has been proved, so it does not claim unconditional closure of
`1+1.699998`.

Run `replay.py` with an external `LEAN_PATH` containing the already-built R66/R65
closure. The script rejects an empty or missing dependency path and checks the recorded
axiom output. Only `propext`, `Classical.choice`, and `Quot.sound` are accepted.
