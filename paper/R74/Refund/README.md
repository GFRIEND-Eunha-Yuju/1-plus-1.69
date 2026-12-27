# First-band refund and the pooled sieve

[RefundTailPooled74.eventual](RefundTailPooled74.lean) proves that every sufficiently large even N satisfies

    63.574906780709701 * H N < sumAP N (small N ordinary) (Joint.combined N)
    Joint.Pooled N 1.7095273605094952
    Budget64.rowFee N ≤ 1.7095273605094952

The pointwise declarations `lower`, `pooled` and `row_fee` require `threshold ≤ N`, `Even N` and `Prefix54.Uniform N`. The eventual declaration uses `Prefix54.eventual`. The pooled error is a parameter in the sieve accounting. The explicit threshold and the article's representation and counting theorems remain open.

## Pointwise improvement

Write z for the first-band hit count, M4 for `Quartic70.fourth N` and U for `Third58.refund N`. In each summand, the fourth moment is the binomial coefficient C(z,4) and the refund is C(z−1,3), with natural subtraction.

* For z at most four, these two values are equal. We use `Tail70.point`.
* For z at least five, we use `Tail66.point`. The increase in the reserved fee is at most 220000 per pair in integer units. At most 11 entries give at most 55 pairs. The kernel checks the finite inequality `RefundTail74.high` with the full 12100000 allowance.

[RefundTail74.point](RefundTail74.lean) keeps the Tail70 reserve in both cases. After summation, `RefundTail74.moments` replaces the quartic charge 16.7501726 by 11.4294179 and places 5.3207547 times U on the right. The subsequent ledger spends U exactly once. This comparison improves the lower bound without assuming a positive proportional lower bound for U.

[RefundTailPooled74](RefundTailPooled74.lean) uses the [R74 triple estimates](../Triple/) and retains the mixed coefficient 2.1712685. The previous [common-scale bound](../Linear/) had pooled error 1.709895341166445926. The new lower coefficient is still short of `R - 18 * 1.699998` by strictly between 0.171528489170913 and 0.171528489170914. This gap measures the current estimate, with no upper bound asserted for the actual signed sum.

## Missing estimate for a positive refund

[RefundFloorProbe73](RefundFloorProbe73.lean) proves (4/11) M4 ≤ U ≤ M4. The theorem `third_cannot_force` gives an abstract histogram matching the actual moments of orders zero through three, with positive third moment and zero refund.

[RefundFloorBarrier74.refund_iff_restricted](RefundFloorBarrier74.lean) identifies the equivalent remaining input. One needs a fixed positive c such that for every sufficiently large even n,

    c * H n ≤ ∑ t ∈ (J12a.band n 0).powersetCard 4,
      V04.restricted n ordinary (fun _ => 1) (modulus t).

`direct_factor_nonpos` proves that the lower linear sieve factor at the ordinary cutoff is nonpositive for every first-band quadruple when modulus times radius is at most the square root of N. These are limitations of two methods. They give no arithmetic counterexample. `old_refund_only_cap` concerns the old lower-bound expression after the triple estimate.

## Verification scope

This directory is an incremental proof record. Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) compiled the five files in an isolated output directory. R64A01, Quartic70, R71A14 and R71A13 were also compiled there. Other project and Mathlib imports, including three R74 Triple modules, used existing build artifacts. The project targets Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The build cache did not expose an independently verifiable Mathlib Git HEAD. A full clean build from the public checkout remains unverified.

With the upstream modules available under their original names on LEAN_PATH, run the following in a fresh copy of this directory.

```sh
set -eu
sha256sum -c SHA256SUMS
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in RefundFloorProbe73 RefundFloorBarrier74 RefundTail74 RefundTailPooled74 RefundTailAudit74
do
  lean -j2 -M22000 -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=1048576 -o "$m.olean" "$m.lean"
done
```

[RefundTailAudit74](RefundTailAudit74.lean) checks the imported types of the eventual bound and the missing-input equivalence. All printed axiom lists contained only `propext`, `Classical.choice` and `Quot.sound`.
