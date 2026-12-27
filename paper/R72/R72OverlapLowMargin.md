# R72 overlap and low-spill audit

This snapshot audits the proposed positive terms in the overlap ledger. It does not claim the unconditional 1+1.699998 theorem.

## Fresh verification

The source was compiled from src/R72OverlapLowMargin.lean with the project dev66 wrapper and Lean 4.36.0. The kernel axiom output for all eight exported claims contains only propext, Classical.choice, and Quot.sound.

## Verified conclusions

low_spill_identically_zero proves R71A15.lowSpill N = 0 for every natural N. The reason is structural. The summation domain is Base57.clean N minus Base59.single N, while the nonzero branches of lowBonus require either membership in BQ19.positive N or a singleton start-card. Both are filtered into Base59.single.

low_spill_no_uniform_positive proves that no positive constant can be a uniform lower bound for the current lowSpill definition.

marked_quantitative exposes the available lower bound

    0.00383009723009 * H N - 1.005057 * totalErr N < markedSpill N

marked_strict_positive proves strict positivity under threshold ≤ N, evenness, and Prefix54.Uniform N. This is a genuine local positive statement.

overlap_marked_identity proves the exact ledger identity

    overlapCharge + markedSpill
      = independent - (589 / 1698) * lowHits - surplusSum
        - (spill - markedSpill)

spill_minus_marked_nonnegative proves 0 ≤ spill - markedSpill. Consequently no_extra_marked_credit proves that adding markedSpill to overlapCharge cannot create a positive net overlap credit. The positive marked slice is already paid from the existing spill account.

## Audit result

There is a legal positive markedSpill term under the uniform prefix estimate. It does not supply a new global margin in the current ledger. The current lowSpill route is formally excluded because that term is identically zero. The remaining target gap and the final Joint.Pooled assembly remain open.
