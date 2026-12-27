import MomentPair74

set_option autoImplicit false
open Filter Article169 Article169.Sift

example : ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N 1.699998 :=
  R74PairGrid.target

example : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.627828987382673562 :=
  MomentPair74.pooled

example (h : ∀ᶠ N : ℕ in atTop, Even N → Peak66.pending N ≤ 65.04541559034849001137 * H N) :
    ∀ᶠ N : ℕ in atTop, Even N →
      Joint.Pooled N 1.699998 ∧ (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) :=
  MomentPair74.eventual_of_pending h

#print axioms Article169.R74PairGrid.target
#print axioms Article169.MomentPair74.pooled
#print axioms Article169.MomentPair74.budget_iff
#print axioms Article169.MomentPair74.count_of_budget
#print axioms Article169.MomentPair74.count_of_moments
#print axioms Article169.MomentPair74.count_of_pending
#print axioms Article169.MomentPair74.eventual_of_pending
