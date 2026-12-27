# Pooled to D b170 bridge audit

Date: 2026-12-27 UTC
Lean: 4.36.0
Lean commit: 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9

## Fresh theorem

The source file PooledToDBridgeFresh.lean contains these declarations.

- Article169.PooledToDBridgeFresh.joint_pooled_to_D_b170
- Article169.PooledToDBridgeFresh.joint_pooled_to_liliu_b170
- Article169.PooledToDBridgeFresh.target_sum_to_D_b170
- Article169.PooledToDBridgeFresh.bridge_shape

The first theorem has the exact target type

  Joint.Pooled N 1.699998
  AND Joint.Groups N ea
  AND Pricing.Upper N eb
  AND 1 / 10^98 <= ea
  AND 1.699998 + ea + eb + 1 / 10^98 <= 1 / 25000

implies

  3439258 / 10^12 * H N < D b170 N.

The proof is a direct application of Article169.Joint.from_groups. The D-to-Li-Liu theorem is then applied separately in joint_pooled_to_liliu_b170.

## Audit result

The bridge is fully closed as a conditional Lean theorem. It has no sorry, admit, custom axiom, or hidden numerical premise. The fresh log records only

  propext
  Classical.choice
  Quot.sound

The bridge is not an unconditional theorem from Joint.Pooled alone. The source type of Joint.from_groups explicitly requires the group ledger, the independent upper-sieve ledger, and the fee inequality. These three producers are not present in the current source closure.

The target_sum_to_D_b170 theorem also requires the explicit target sum lower bound

  63.746435269887 * H N <=
    sumAP N (small N ordinary) (Joint.combined N)

and the same group, upper, and fee inputs.

## Current gap

The current Strong66 certificate is Joint.Pooled N 1.710929119554. Its parameter is larger than 1.699998, so the existing monotonicity theorem goes in the opposite direction for the requested target. The current certificate also does not provide the target fee ledger. Therefore it cannot instantiate joint_pooled_to_D_b170.

The remaining work for an unconditional result is to produce, for every sufficiently large even N, the target pooled lower bound together with Joint.Groups, Pricing.Upper, and the displayed fee budget. This file does not claim that those producers exist.
