import JointRank74

set_option autoImplicit false
set_option pp.fullNames true
open Article169

#check @Joint.full_lower
#print Joint.Pooled
#check @Budget64.exact_rows
#check @Pool74.raw
#check @Pool74.lower
#check @Pool74.eventual
#check @R74PairGrid.shared
#check @R74PairGrid.finite
#check @R74PairGrid.pooled
#check @R74PairGrid.eventual
#check @Count74.ranks
#check @Count74.rank_count
#check @Count74.short
#check @Count74.joint
#print Count74.Budget
#print Statement312
#print Reduction74.cost
#print Reduction74.Remaining
#print MarkedRank74.saved
#print MarkedReduction74.Remaining
#print JointRank74.rowCredit
#print JointRank74.rowNet
#print JointRank74.rankNet

#check @Article169.Pool74.pooled_of_le
#print axioms Article169.Pool74.pooled_of_le
#check @Article169.Pool74.pooled
#print axioms Article169.Pool74.pooled
#check @Article169.R74PairGrid.lower
#print axioms Article169.R74PairGrid.lower
#check @Article169.R74PairGrid.target
#print axioms Article169.R74PairGrid.target
#check @Article169.R74PairGrid.count_of_bill
#print axioms Article169.R74PairGrid.count_of_bill
#check @Article169.Count74.statement
#print axioms Article169.Count74.statement
#check @Article169.Reduction74.price
#print axioms Article169.Reduction74.price
#check @Article169.Reduction74.printed
#print axioms Article169.Reduction74.printed
#check @Article169.MarkedReduction74.lower
#print axioms Article169.MarkedReduction74.lower
#check @Article169.MarkedReduction74.stronger_allowance
#print axioms Article169.MarkedReduction74.stronger_allowance
#check @Article169.MarkedReduction74.of_old
#print axioms Article169.MarkedReduction74.of_old
#check @Article169.MarkedReduction74.count
#print axioms Article169.MarkedReduction74.count
#check @Article169.MarkedReduction74.printed
#print axioms Article169.MarkedReduction74.printed
#check @Article169.MarkedReduction74.eventual
#print axioms Article169.MarkedReduction74.eventual
#check @Article169.MarkedReduction74.count_of_cost
#print axioms Article169.MarkedReduction74.count_of_cost
#check @Article169.JointRank74.pointwise
#print axioms Article169.JointRank74.pointwise
#check @Article169.JointRank74.fee
#print axioms Article169.JointRank74.fee
#check @Article169.JointRank74.pooled
#print axioms Article169.JointRank74.pooled
#check @Article169.JointRank74.target
#print axioms Article169.JointRank74.target
#check @Article169.JointRank74.rank
#print axioms Article169.JointRank74.rank
#check @Article169.JointRank74.joint
#print axioms Article169.JointRank74.joint
#check @Article169.JointRank74.count
#print axioms Article169.JointRank74.count
#check @Article169.JointRank74.printed
#print axioms Article169.JointRank74.printed

example : ∀ᶠ N : ℕ in Filter.atTop, Even N → Joint.Pooled N 1.699998 :=
  Pool74.pooled

example : ∀ᶠ N : ℕ in Filter.atTop, Even N → Joint.Pooled N 1.699998 :=
  R74PairGrid.target

example : ∀ᶠ N : ℕ in Filter.atTop, Even N → Joint.Pooled N 1.699998 :=
  JointRank74.target
