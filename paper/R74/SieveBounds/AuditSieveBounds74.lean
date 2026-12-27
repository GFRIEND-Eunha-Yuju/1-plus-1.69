import R74Coefficients
import R74Frontier
import R74PairAudit

open Article169 Filter
example : ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N 1.699998 :=
  R74PairGrid.target
example : ∀ᶠ N : ℕ in atTop, Even N →
    63.746435 * H N < Budget64.S N := by
  filter_upwards [R74PairGrid.eventual, eventually_ge_atTop threshold] with N h hn he
  linarith only [(h he).1, P13.hpos (above hn)]

#print axioms Article169.R74Coefficients.grid_price
#print axioms Article169.R74Coefficients.combined_price
#print axioms Article169.R74Coefficients.direct_price
#print axioms Article169.R74Coefficients.collected
#print axioms Article169.R74Coefficients.rounding
#print axioms Article169.R74Coefficients.budget
#print axioms Article169.R74Refund.refund_bounds
#print axioms Article169.R74Refund.net
#print axioms Article169.R74Refund.before_triples
#print axioms Article169.R74Refund.signed_lower
#print axioms Article169.R74Refund.sharp
#print axioms Article169.R74Refund.pooled
#print axioms Article169.R74Refund.row_fee
#print axioms Article169.R74Refund.eventual
#print axioms Article169.R74Refund.exact_gap
#print axioms Article169.R74Refund.realized
#print axioms Article169.R74Refund.direct_ceiling
#print axioms Article169.R74Refund.raw_requires
#print axioms Article169.R74Refund.joint_requires
#print axioms Article169.R74Refund.joint_success_implies_raw
#print axioms Article169.R74Refund.guaranteed
#print axioms Article169.R74Refund.near_floor
#print axioms Article169.R74Refund.ceiling_of_guarantee
#print axioms Article169.R74Refund.not_enough
#print axioms Article169.R74Refund.not_enough_exact
#print axioms Article169.R74Refund.combined
#print axioms Article169.R74Refund.realized_system
#print axioms Article169.R74Refund.finite
#print axioms Article169.R74Refund.guarantee
#print axioms Article169.R74Refund.sharp_pooled
#print axioms Article169.R74Refund.eventual_sharp
#print axioms Article169.R74Refund.boundary
#print axioms Article169.R74Refund.optimal_iff
#print axioms Article169.R74Refund.strict_gap
#print axioms Article169.R74Refund.cannot_reach
#print axioms Article169.R74Refund.envelope_lower
#print axioms Article169.R74Refund.direct_grid_ceiling
#print axioms Article169.R74Refund.active_iff
#print axioms Article169.R74Refund.target_iff
#print axioms Article169.R74Refund.necessary
#print axioms Article169.R74Refund.sufficient
#print axioms Article169.R74Refund.eventual_criterion
#print axioms Article169.R74PairGrid.reserve
#print axioms Article169.R74PairGrid.unused_nonneg
#print axioms Article169.R74PairGrid.bonus_nonneg
#print axioms Article169.R74PairGrid.shared
#print axioms Article169.R74PairGrid.finite
#print axioms Article169.R74PairGrid.lower
#print axioms Article169.R74PairGrid.blend
#print axioms Article169.R74PairGrid.pooled
#print axioms Article169.R74PairGrid.eventual
#print axioms Article169.R74PairGrid.target
#print axioms Article169.R74PairGrid.count_with_bill
#print axioms Article169.R74PairGrid.count_of_bill
#print axioms Article169.R74PairAudit.reserve_price
#print axioms Article169.R74PairAudit.mass_price
#print axioms Article169.R74PairAudit.weights
#print axioms Article169.R74PairAudit.error_limit
#print axioms Article169.R74PairAudit.of_error
#print axioms Article169.R74PairAudit.eventual_blend
#print axioms Article169.R74PairAudit.eventual_bill
