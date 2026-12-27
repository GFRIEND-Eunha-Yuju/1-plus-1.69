# Two refunds and the unrounded fourth-moment price

[The threshold theorem](R74JointScale.lean#L77) proves that some `n₀ ≥ threshold`
works for every even `N ≥ n₀`. It gives both

    Joint.Pooled N 1.709527360509444978
    Budget64.rowFee N ≤ 1.709527360509444978.

These are estimates for the sieve error. They give no explicit value of
`n₀`. The representation and counting theorems for `1+1.699998` remain open.

## Contributions and exact arithmetic

The parallel Moment work established the joint refund inequality and a
pooled bound of `1.709527360509496`. [R74JointInput](R74JointInput.lean)
isolates the required proofs from `MomentSwitch74.lean` (Git blob
`4ceefe4d6ba98467ee10e8805fc7a1030d8a3489`) and `MomentNet74.lean`
(`07e21043d943f0d8c570fa27057d171a8d0574cb`) in a separate namespace.
The original `MomentJoint74.lean` has blob
`f8e9bea12dcd141c1f179aad641995302f2c9b83`.

This refinement applies [R74CommonScale.fourth](R74CommonScale.lean)
and retains the margins of the mass-density estimate, both triple prices,
the fourth price and the prefix estimate, along with the logarithmic and
marked error terms. The gain over the Moment bound is exactly
`0.000000000000051022`. The formal lower bound in
[R74JointScale.lower](R74JointScale.lean#L46) is

    C H N + gains N ≤ Budget64.S N
    C = 63.574906780710604524092945875813550516 - 404.54593981000418 / 10^139.

This holds for even `N ≥ threshold`. The proof of `0 < gains N` also uses
`Prefix54.Uniform N`, obtained eventually via `Prefix54.eventual`.

## Remaining sufficient estimate

The gap `R - 18 * 1.699998 - C` lies strictly between
`0.171528489170009591` and `0.171528489170009592`.
The theorem [target_of_weighted_triples](R74JointScale.lean#L96) proves that
under the pointwise hypotheses it suffices to show

    5.221366 A + 11.840306 T ≤ 1.769513184721563297 H N + 51.185016 totalErr N.

Here `A` sums the third binomial moments of all early hits over the survivors,
and `T = Base58.triples N` counts the first band. **This inequality remains
an assumption.** It is sufficient for the pooled target. The proof makes
no claim that it is necessary or that the pooled target settles all parts
of the article.

## Replay

After the four [base modules](README.md#replay-scope), make the compiled
`Tail66` module available and run the same Lean command on
`R74JointInput.lean`, then `R74JointScale.lean`. Both were freshly compiled
using Lean 4.36.0 with cached upstream dependencies. The two input checks
and the nine new theorem checks printed only `propext`, `Classical.choice`
and `Quot.sound`.
