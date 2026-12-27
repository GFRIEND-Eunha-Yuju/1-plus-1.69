# Corrected ledger exact target assembly

This artifact isolates the exact arithmetic bridge from the corrected R71 ledger to `Article169.Joint.Pooled N 1.699998`.

## Verified Lean results

`CorrectedLedgerAssembly73.lean` fresh-compiles with Lean 4.36.0. Its checked declarations use only

```text
propext
Classical.choice
Quot.sound
```

The exact corrected coefficient is

```text
318086877197383169608027973 / 5000000000000000000000000
```

The remaining target gap is

```text
4517094064139306786295839 / 35000000000000000000000000
≈ 0.1290598304039801939.
```

The theorem

```lean
Article169.CorrectedLedgerAssembly73.pooled_of_corrected_ledger
```

proves the target when a credit `C` satisfies

```lean
correctedLedgerGap * H N ≤ C
correctedLedgerCoeff * H N + C ≤
  sumAP N (small N ordinary) (Joint.combined N)
```

The same file proves that the corrected coefficient alone is strictly below the target coefficient. It also proves that the known `0.5004` tail-price gain is smaller than this gap.

## Status

This is an exact assembly and audit layer. It does not claim the missing analytic credit. The full unconditional `1+1.699998` theorem remains open until a producer for that credit is formally proved.

The monotonicity direction is recorded explicitly. A target pooled theorem implies the already available `1.710929119554` theorem. The reverse implication is unavailable from monotonicity.

## Source-level coefficient warning

The current `Tail70.moments` source contains the `[1,2]` mixed-term coefficient `2.1712685`, while the corrected scalar ledger uses `0.21712685`. The Lean audit theorem `source_vs_corrected_mixed_term` records their exact difference as `1.95414165`. A new analytic proof is required to replace the source coefficient. The corrected scalar is therefore not treated as an unconditional lower-bound producer here.
