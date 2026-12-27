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

## R72 no-go analysis

The local inequalities were checked for logical sufficiency. `NoGo72.lean` contains two kernel-checked scalar countermodels.

The first satisfies the current direct `Strong66` pooled ledger while failing the coefficient required by `Joint.Pooled N (349999/500000)`. The missing same-ledger estimate is at least

```text
0.196760151965614115499761428571428... * H N
```

The second satisfies the current single, short-window, shifted-net interval, and monotonicity constraints with `short = 0`, `shiftedNet = 0.8 H`, and `D b170 N = 0`. It shows that the current scalar inequalities do not imply the target count.

The exact bridge types are

```lean
theorem pooled_1699998
    {N : ℕ} (hn : Article169.threshold ≤ N)
    (he : Even N) (hb : Article169.Prefix54.Uniform N) :
    Article169.Joint.Pooled N (349999 / 500000 : ℝ)

theorem shiftedNet_target
    {N : ℕ} (hn : Article169.threshold ≤ N)
    (he : Even N) (hb : Article169.Prefix54.Uniform N) :
    Article169.Shift59.shiftedNet N 0.2945 ≤
      0.73315721247 * Article169.H N
```

`Article169.NoGo72.target_of_shiftedNetTarget` verifies that the second type feeds directly into `Window60.count`. The fixed article threshold also needs the finite interface

```lean
theorem prefix_at_printed_threshold :
  ∀ N : ℕ, Article169.E 7 14000 ≤ N → Article169.Prefix54.Uniform N
```

This R72 audit remains a progress snapshot. It does not claim unconditional closure.

## Release audit scope

The manifest now covers all current R72 Lean sources and checks their hashes. The replay script performs the complete manifest audit and replays `R72PooledMono` when an external R66/R65 dependency path is supplied. The remaining six files are auxiliary snapshots with separate status notes and are not silently counted as part of the single-artifact fresh replay.

## Prefix54 explicit threshold audit

The new Prefix54ExplicitAudit72.lean file isolates the explicit-threshold
obligation. The existing Prefix54.eventual theorem proves an atTop
statement and therefore yields some cutoff. It does not prove that this
cutoff is at most E 7 14000.

The proof obtains existential parameters B and K from
BombieriVinogradovMax, then uses Wider51.level B and
Distribution51.absorb K, both of which are also eventual statements. The
current interfaces contain no numerical bounds that place their cutoffs
below the printed tower.

The fresh Lean 4.36.0 audit and its axiom transcript are recorded in
Prefix54ExplicitAudit72Axioms.log. Only propext, Classical.choice, and
Quot.sound occur. The audit records the missing explicit producer without
claiming that Uniform N fails at the printed threshold.

## Fresh Pooled-to-D bridge

`PooledToDBridgeFresh.lean` fresh-compiles the exact conditional bridge

```lean
Joint.Pooled N 1.699998 →
Joint.Groups N ea → Pricing.Upper N eb →
1 / 10^98 ≤ ea →
1.699998 + ea + eb + 1 / 10^98 ≤ 1 / 25000 →
3439258 / 10^12 * H N < D b170 N
```

The companion theorem `joint_pooled_to_liliu_b170` continues to the Li-Liu
predicate. The fresh log contains only `propext`, `Classical.choice`, and
`Quot.sound`.

The bridge is closed under these explicit hypotheses. `Joint.Pooled` alone does
not instantiate the theorem because the current source has no verified
producers for `Joint.Groups`, `Pricing.Upper`, and the displayed fee budget at
the target parameter. The full unconditional result remains open.
