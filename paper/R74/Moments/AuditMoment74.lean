import MomentBudget74

set_option autoImplicit false
open Filter
open Article169 Article169.Sift

example : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.709527360509496 ∧ Budget64.rowFee N ≤ 1.709527360509496 :=
  MomentJoint74.eventual

example {N : ℕ} (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.574906780709701 * H N + 56.51257543029838 * (H N / Real.log N) <
      Budget64.S N := MomentJoint74.lower hn he hb

example {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    ¬ ((R - 18 * 1.699998) * H N ≤ MomentPool74.L N) :=
  MomentBudget74.frozen_impossible hn he

example (h : ∀ᶠ N : ℕ in atTop, Even N → Base58.triples N ≤ 0.00888692790165684 * H N) :
    ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N 1.699998 :=
  MomentBudget74.eventual_of_triples h

example {N : ℕ} (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N ≤ 63.5748448740477 * H N + 56.51257543029838 * (H N / Real.log N)) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) :=
  MomentJoint74.count_of_bill hn he hb h

#print axioms Article169.MomentPool74.fourth_eq
#print axioms Article169.MomentPool74.credit_le_fourth
#print axioms Article169.MomentPool74.direct
#print axioms Article169.MomentPool74.retained
#print axioms Article169.MomentPool74.capped
#print axioms Article169.MomentPool74.shortfall
#print axioms Article169.MomentPool74.pooled_of_balance
#print axioms Article169.MomentTail74.reserve
#print axioms Article169.MomentTail74.net
#print axioms Article169.MomentTail74.raw
#print axioms Article169.MomentTail74.refund_part
#print axioms Article169.MomentTail74.lower
#print axioms Article169.MomentTail74.pooled
#print axioms Article169.MomentTail74.eventual
#print axioms Article169.MomentTail74.paid_of_pending
#print axioms Article169.MomentTail74.count_of_pending
#print axioms Article169.MomentSwitch74.high
#print axioms Article169.MomentSwitch74.point
#print axioms Article169.MomentNet74.moments
#print axioms Article169.MomentNet74.net
#print axioms Article169.MomentNet74.raw
#print axioms Article169.MomentNet74.lower
#print axioms Article169.MomentNet74.pooled
#print axioms Article169.MomentNet74.eventual
#print axioms Article169.MomentNet74.pooled_of_debit
#print axioms Article169.MomentNet74.count_of_bill
#print axioms Article169.MomentJoint74.net
#print axioms Article169.MomentJoint74.shared
#print axioms Article169.MomentJoint74.lower
#print axioms Article169.MomentJoint74.pooled
#print axioms Article169.MomentJoint74.eventual
#print axioms Article169.MomentJoint74.improvement
#print axioms Article169.MomentJoint74.count_of_bill
#print axioms Article169.MomentBudget74.direct_max
#print axioms Article169.MomentBudget74.frozen_iff
#print axioms Article169.MomentBudget74.frozen_impossible
#print axioms Article169.MomentBudget74.net66
#print axioms Article169.MomentBudget74.first_lower
#print axioms Article169.MomentBudget74.residual_iff
#print axioms Article169.MomentBudget74.of_residual
#print axioms Article169.MomentBudget74.of_triples
#print axioms Article169.MomentBudget74.eventual_of_triples
