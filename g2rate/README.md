# G2Rate exact 6.63 threshold adapter

Status: verified conditional adapter. This directory does not claim that the sharp-price estimate has been proved.

## Formal statements

G2RateThreshold73.lean defines the local exact body PooledCT4RateEv, matching the root proposition:

    ∃ threshold, ∀ N, InRange N → threshold ≤ N →
      unrestrictedDensity (chartDs N)
          (lamCT4 N (PZ N) thetaZhu (Dlev6 N))
        + (1 / 10^100) * (CN N / Real.log N)
        ≤ (663 / 100) * (CN N / Real.log N)

It proves these three results.

- pooledCT4RateAt_of_sharpPrice
- pooledCT4RateEvExact_of_sharpPrice
- pooledCT4RateEvExact_of_sharpPrice_at_E7_14000

The last theorem constructs the eventual witness exactly as E 7 14000.

Its only analytic input is the explicit premise

    ∀ N, InRange N → E 7 14000 ≤ N →
      pooledCT4SharpPrice N ≤
        (27799 / 1000000) * (CN N / Real.log N)

## Verification

The source was replayed with Lean 4.36.0 in the pinned farm closure.

The reported axioms for all three theorems are

    [propext, Classical.choice, Quot.sound]

The source hash is

    7d3def1406dae5cf2294bc268733780550bf3b1de86bbe874295e31d7422f021

The generated object hash is

    305bd5835d0476b2bc97820f716c1149d7c87ebeb47d1436f3b29c740d1d704d

## Remaining obligation

No current accepted-input producer was found for the sharp-price premise. The existing PooledSharp.lean theorem derives the 6.63 rate from that premise and explicitly labels it as an unproved residual estimate. Therefore this commit closes the threshold assembly and leaves the analytic G2Rate producer open.
