import Route60.Base60
import Route60.Direct60
import Route60.Gross60
import Route60.Moment60
import Route60.Pool60
import Route60.Q01
import Route60.Q02
import Route60.Q03
import Route60.Q04
import Route60.Q05
import Route60.Q06
import Route60.Q07
import Route60.Q08
import Route60.Q09
import Route60.Q10
import Route60.Q11
import Route60.Q12
import Route60.Q13
import Route60.Q14
import Route60.Q15
import Route60.Q16
import Route60.Q17
import Route60.Q18
import Route60.Q19
import Route60.Q20
import Route60.Side60
import Route60.Window60

set_option maxRecDepth 32768
open Article169 Filter Real
#check Article169.Direct60.mixed_lower
#print axioms Article169.Direct60.mixed_lower
#check Article169.Direct60.off_weight
#print axioms Article169.Direct60.off_weight
#check Article169.Direct60.second_cap
#print axioms Article169.Direct60.second_cap
#check Article169.Direct60.first_floor
#print axioms Article169.Direct60.first_floor
#check Article169.Direct60.centre
#print axioms Article169.Direct60.centre
#check Article169.Direct60.debit_lower
#print axioms Article169.Direct60.debit_lower
#check Article169.Direct60.cap
#print axioms Article169.Direct60.cap
#check Article169.Direct60.signed_cap
#print axioms Article169.Direct60.signed_cap
#check Article169.Direct60.upper
#print axioms Article169.Direct60.upper
#check Article169.Direct60.collisions
#print axioms Article169.Direct60.collisions
#check Article169.Direct60.distinct
#print axioms Article169.Direct60.distinct
#check Article169.Direct60.eventual
#print axioms Article169.Direct60.eventual
#check Article169.Gross60.complement
#print axioms Article169.Gross60.complement
#check Article169.Gross60.gross
#print axioms Article169.Gross60.gross
#check Article169.Gross60.band
#print axioms Article169.Gross60.band
#check Article169.Gross60.single_lower
#print axioms Article169.Gross60.single_lower
#check Article169.Gross60.shifted_lower
#print axioms Article169.Gross60.shifted_lower
#check Article169.Gross60.count
#print axioms Article169.Gross60.count
#check Article169.Moment60.mixed_floor
#print axioms Article169.Moment60.mixed_floor
#check Article169.Moment60.hits_floor
#print axioms Article169.Moment60.hits_floor
#check Article169.Moment60.debit_floor
#print axioms Article169.Moment60.debit_floor
#check Article169.Moment60.cap
#print axioms Article169.Moment60.cap
#check Article169.Moment60.ordered
#print axioms Article169.Moment60.ordered
#check Article169.Moment60.rebate
#print axioms Article169.Moment60.rebate
#check Article169.Moment60.full
#print axioms Article169.Moment60.full
#check Article169.Moment60.lower
#print axioms Article169.Moment60.lower
#check Article169.Moment60.pooled
#print axioms Article169.Moment60.pooled
#check Article169.Moment60.eventual
#print axioms Article169.Moment60.eventual
#check Article169.Pool60.second
#print axioms Article169.Pool60.second
#check Article169.Pool60.rebate
#print axioms Article169.Pool60.rebate
#check Article169.Pool60.full
#print axioms Article169.Pool60.full
#check Article169.Pool60.lower
#print axioms Article169.Pool60.lower
#check Article169.Pool60.pooled
#print axioms Article169.Pool60.pooled
#check Article169.Pool60.reprice
#print axioms Article169.Pool60.reprice
#check Article169.Pool60.gap
#print axioms Article169.Pool60.gap
#check Article169.Pool60.eventual
#print axioms Article169.Pool60.eventual
#check Article169.Pool60.candidates
#print axioms Article169.Pool60.candidates
#check Article169.Pool60.count
#print axioms Article169.Pool60.count
#check Article169.Pool60.combine
#print axioms Article169.Pool60.combine
#check Article169.Pool60.eventual_count
#print axioms Article169.Pool60.eventual_count
#check Article169.Pool60.article
#print axioms Article169.Pool60.article
#check Article169.BQ01.card
#print axioms Article169.BQ01.card
#check Article169.BQ01.pairs
#print axioms Article169.BQ01.pairs
#check Article169.BQ02.gain_nonneg
#print axioms Article169.BQ02.gain_nonneg
#check Article169.BQ02.logGain_nonneg
#print axioms Article169.BQ02.logGain_nonneg
#check Article169.BQ02.point
#print axioms Article169.BQ02.point
#check Article169.BQ02.mass_eq
#print axioms Article169.BQ02.mass_eq
#check Article169.BQ02.charge_eq
#print axioms Article169.BQ02.charge_eq
#check Article169.BQ02.short_eq
#print axioms Article169.BQ02.short_eq
#check Article169.BQ02.long_eq
#print axioms Article169.BQ02.long_eq
#check Article169.BQ02.charge_debit_le
#print axioms Article169.BQ02.charge_debit_le
#check Article169.BQ02.sharp
#print axioms Article169.BQ02.sharp
#check Article169.BQ02.charge_gain_le
#print axioms Article169.BQ02.charge_gain_le
#check Article169.BQ03.off_subset_rest
#print axioms Article169.BQ03.off_subset_rest
#check Article169.BQ03.off_size
#print axioms Article169.BQ03.off_size
#check Article169.BQ03.debit_with_gap
#print axioms Article169.BQ03.debit_with_gap
#check Article169.BQ03.debit_lower
#print axioms Article169.BQ03.debit_lower
#check Article169.BQ04.isolate
#print axioms Article169.BQ04.isolate
#check Article169.BQ04.side_cap
#print axioms Article169.BQ04.side_cap
#check Article169.BQ04.clean_one
#print axioms Article169.BQ04.clean_one
#check Article169.BQ04.keep_sharp
#print axioms Article169.BQ04.keep_sharp
#check Article169.BQ04.keep
#print axioms Article169.BQ04.keep
#check Article169.BQ05.grid_bounds
#print axioms Article169.BQ05.grid_bounds
#check Article169.BQ05.comparison
#print axioms Article169.BQ05.comparison
#check Article169.BQ05.discrepancy
#print axioms Article169.BQ05.discrepancy
#check Article169.BQ05.density
#print axioms Article169.BQ05.density
#check Article169.BQ05.grid_floor
#print axioms Article169.BQ05.grid_floor
#check Article169.BQ05.explicit
#print axioms Article169.BQ05.explicit
#check Article169.BQ05.upper
#print axioms Article169.BQ05.upper
#check Article169.BQ05.support_floor
#print axioms Article169.BQ05.support_floor
#check Article169.BQ05.product_floor
#print axioms Article169.BQ05.product_floor
#check Article169.BQ05.test_floor
#print axioms Article169.BQ05.test_floor
#check Article169.BQ06.credit_nonneg
#print axioms Article169.BQ06.credit_nonneg
#check Article169.BQ06.row_charge
#print axioms Article169.BQ06.row_charge
#check Article169.BQ06.charged
#print axioms Article169.BQ06.charged
#check Article169.BQ06.finite
#print axioms Article169.BQ06.finite
#check Article169.BQ06.count
#print axioms Article169.BQ06.count
#check Article169.BQ06.eventual_charged
#print axioms Article169.BQ06.eventual_charged
#check Article169.BQ06.eventual
#print axioms Article169.BQ06.eventual
#check Article169.BQ06.without_off
#print axioms Article169.BQ06.without_off
#check Article169.BQ07.a_le_h
#print axioms Article169.BQ07.a_le_h
#check Article169.BQ07.a_add_b
#print axioms Article169.BQ07.a_add_b
#check Article169.BQ07.identity
#print axioms Article169.BQ07.identity
#check Article169.BQ07.block
#print axioms Article169.BQ07.block
#check Article169.BQ07.explicit_lower
#print axioms Article169.BQ07.explicit_lower
#check Article169.BQ07.explicit_upper
#print axioms Article169.BQ07.explicit_upper
#check Article169.BQ07.bounds
#print axioms Article169.BQ07.bounds
#check Article169.BQ07.lower
#print axioms Article169.BQ07.lower
#check Article169.BQ07.upper
#print axioms Article169.BQ07.upper
#check Article169.BQ08.mixed_lower
#print axioms Article169.BQ08.mixed_lower
#check Article169.BQ08.explicit_lower
#print axioms Article169.BQ08.explicit_lower
#check Article169.BQ09.shift_split
#print axioms Article169.BQ09.shift_split
#check Article169.BQ09.single_balance
#print axioms Article169.BQ09.single_balance
#check Article169.BQ09.exact_F
#print axioms Article169.BQ09.exact_F
#check Article169.BQ09.upper_sharp
#print axioms Article169.BQ09.upper_sharp
#check Article169.BQ09.upper
#print axioms Article169.BQ09.upper
#check Article169.BQ10.single_reduction
#print axioms Article169.BQ10.single_reduction
#check Article169.BQ10.pair_upper
#print axioms Article169.BQ10.pair_upper
#check Article169.BQ10.explicit_error
#print axioms Article169.BQ10.explicit_error
#check Article169.BQ10.lower
#print axioms Article169.BQ10.lower
#check Article169.BQ10.eventual
#print axioms Article169.BQ10.eventual
#check Article169.BQ11.transfer
#print axioms Article169.BQ11.transfer
#check Article169.BQ11.explicit_one
#print axioms Article169.BQ11.explicit_one
#check Article169.BQ11.explicit_two
#print axioms Article169.BQ11.explicit_two
#check Article169.BQ11.explicit_lower
#print axioms Article169.BQ11.explicit_lower
#check Article169.BQ11.one
#print axioms Article169.BQ11.one
#check Article169.BQ11.two
#print axioms Article169.BQ11.two
#check Article169.BQ11.lower
#print axioms Article169.BQ11.lower
#check Article169.BQ11.mixed_of_eq
#print axioms Article169.BQ11.mixed_of_eq
#check Article169.BQ11.eventual
#print axioms Article169.BQ11.eventual
#check Article169.BQ12.pair_bound
#print axioms Article169.BQ12.pair_bound
#check Article169.BQ12.credit_nonneg
#print axioms Article169.BQ12.credit_nonneg
#check Article169.BQ12.reserve_nonneg
#print axioms Article169.BQ12.reserve_nonneg
#check Article169.BQ12.gap
#print axioms Article169.BQ12.gap
#check Article169.BQ12.joint_error
#print axioms Article169.BQ12.joint_error
#check Article169.BQ12.joint
#print axioms Article169.BQ12.joint
#check Article169.BQ12.eventual
#print axioms Article169.BQ12.eventual
#check Article169.BQ13.pair_support
#print axioms Article169.BQ13.pair_support
#check Article169.BQ13.block_hits
#print axioms Article169.BQ13.block_hits
#check Article169.BQ13.mixed_eq_of_card
#print axioms Article169.BQ13.mixed_eq_of_card
#check Article169.BQ13.mixed_eq
#print axioms Article169.BQ13.mixed_eq
#check Article169.BQ14.side_explicit
#print axioms Article169.BQ14.side_explicit
#check Article169.BQ14.missed_explicit
#print axioms Article169.BQ14.missed_explicit
#check Article169.BQ14.side_bound
#print axioms Article169.BQ14.side_bound
#check Article169.BQ14.missed_bound
#print axioms Article169.BQ14.missed_bound
#check Article169.BQ14.joint
#print axioms Article169.BQ14.joint
#check Article169.BQ14.priced
#print axioms Article169.BQ14.priced
#check Article169.BQ14.correction_nonneg
#print axioms Article169.BQ14.correction_nonneg
#check Article169.BQ14.other_count
#print axioms Article169.BQ14.other_count
#check Article169.BQ14.other_bound
#print axioms Article169.BQ14.other_bound
#check Article169.BQ14.corrected
#print axioms Article169.BQ14.corrected
#check Article169.BQ14.hits_lower
#print axioms Article169.BQ14.hits_lower
#check Article169.BQ15.numerator
#print axioms Article169.BQ15.numerator
#check Article169.BQ15.debit
#print axioms Article169.BQ15.debit
#check Article169.BQ15.joint
#print axioms Article169.BQ15.joint
#check Article169.BQ15.bonus
#print axioms Article169.BQ15.bonus
#check Article169.BQ15.combine
#print axioms Article169.BQ15.combine
#check Article169.BQ15.band
#print axioms Article169.BQ15.band
#check Article169.BQ15.residual
#print axioms Article169.BQ15.residual
#check Article169.BQ15.eventual
#print axioms Article169.BQ15.eventual
#check Article169.BQ15.count
#print axioms Article169.BQ15.count
#check Article169.BQ16.point
#print axioms Article169.BQ16.point
#check Article169.BQ16.moments
#print axioms Article169.BQ16.moments
#check Article169.BQ16.pair01
#print axioms Article169.BQ16.pair01
#check Article169.BQ16.pair02
#print axioms Article169.BQ16.pair02
#check Article169.BQ16.pair11
#print axioms Article169.BQ16.pair11
#check Article169.BQ16.pair12
#print axioms Article169.BQ16.pair12
#check Article169.BQ16.pair22
#print axioms Article169.BQ16.pair22
#check Article169.BQ16.mixed_eq
#print axioms Article169.BQ16.mixed_eq
#check Article169.BQ16.sidePairs_eq
#print axioms Article169.BQ16.sidePairs_eq
#check Article169.BQ16.mixed
#print axioms Article169.BQ16.mixed
#check Article169.BQ16.sidePairs
#print axioms Article169.BQ16.sidePairs
#check Article169.BQ16.grouped
#print axioms Article169.BQ16.grouped
#check Article169.BQ16.refund_lower
#print axioms Article169.BQ16.refund_lower
#check Article169.BQ16.full
#print axioms Article169.BQ16.full
#check Article169.BQ16.lower
#print axioms Article169.BQ16.lower
#check Article169.BQ16.pooled
#print axioms Article169.BQ16.pooled
#check Article169.BQ16.gap
#print axioms Article169.BQ16.gap
#check Article169.BQ16.count
#print axioms Article169.BQ16.count
#check Article169.BQ16.eventual
#print axioms Article169.BQ16.eventual
#check Article169.BQ17.family_sub
#print axioms Article169.BQ17.family_sub
#check Article169.BQ17.off_card
#print axioms Article169.BQ17.off_card
#check Article169.BQ17.missed_eq
#print axioms Article169.BQ17.missed_eq
#check Article169.BQ17.main_missed
#print axioms Article169.BQ17.main_missed
#check Article169.BQ17.missed_sieve
#print axioms Article169.BQ17.missed_sieve
#check Article169.BQ17.missed_explicit
#print axioms Article169.BQ17.missed_explicit
#check Article169.BQ17.missed_bound
#print axioms Article169.BQ17.missed_bound
#check Article169.BQ17.eventual
#print axioms Article169.BQ17.eventual
#check Article169.BQ18.side_floor
#print axioms Article169.BQ18.side_floor
#check Article169.BQ18.anchor_range
#print axioms Article169.BQ18.anchor_range
#check Article169.BQ18.exponents
#print axioms Article169.BQ18.exponents
#check Article169.BQ18.single_rank
#print axioms Article169.BQ18.single_rank
#check Article169.BQ18.support
#print axioms Article169.BQ18.support
#check Article169.BQ18.side_budget
#print axioms Article169.BQ18.side_budget
#check Article169.BQ18.high_exponents
#print axioms Article169.BQ18.high_exponents
#check Article169.BQ18.empty_above
#print axioms Article169.BQ18.empty_above
#check Article169.BQ18.sum_ranks
#print axioms Article169.BQ18.sum_ranks
#check Article169.BQ18.long_card
#print axioms Article169.BQ18.long_card
#check Article169.BQ18.net_eq
#print axioms Article169.BQ18.net_eq
#check Article169.BQ18.shifted_eq
#print axioms Article169.BQ18.shifted_eq
#check Article169.BQ18.side_weight
#print axioms Article169.BQ18.side_weight
#check Article169.BQ18.geometry
#print axioms Article169.BQ18.geometry
#check Article169.BQ18.signed_exponents
#print axioms Article169.BQ18.signed_exponents
#check Article169.BQ18.full_exponents
#print axioms Article169.BQ18.full_exponents
#check Article169.BQ18.gap_pos
#print axioms Article169.BQ18.gap_pos
#check Article169.BQ18.rank_weight
#print axioms Article169.BQ18.rank_weight
#check Article169.BQ18.rank_sum
#print axioms Article169.BQ18.rank_sum
#check Article169.BQ18.charge_eq
#print axioms Article169.BQ18.charge_eq
#check Article169.BQ18.from_six
#print axioms Article169.BQ18.from_six
#check Article169.BQ18.retained_rank
#print axioms Article169.BQ18.retained_rank
#check Article169.BQ18.side_cap
#print axioms Article169.BQ18.side_cap
#check Article169.BQ18.three_pos
#print axioms Article169.BQ18.three_pos
#check Article169.BQ18.four_pos
#print axioms Article169.BQ18.four_pos
#check Article169.BQ18.retained_iff
#print axioms Article169.BQ18.retained_iff
#check Article169.BQ18.expense_eq
#print axioms Article169.BQ18.expense_eq
#check Article169.BQ18.expense_zero
#print axioms Article169.BQ18.expense_zero
#check Article169.BQ18.clipped_nonneg
#print axioms Article169.BQ18.clipped_nonneg
#check Article169.BQ18.row_balance
#print axioms Article169.BQ18.row_balance
#check Article169.BQ18.clipped_three
#print axioms Article169.BQ18.clipped_three
#check Article169.BQ18.tail_eq
#print axioms Article169.BQ18.tail_eq
#check Article169.BQ18.tail_nonneg
#print axioms Article169.BQ18.tail_nonneg
#check Article169.BQ18.truncation_eq
#print axioms Article169.BQ18.truncation_eq
#check Article169.BQ18.truncation
#print axioms Article169.BQ18.truncation
#check Article169.BQ18.tail_counts
#print axioms Article169.BQ18.tail_counts
#check Article169.BQ18.tail_strict
#print axioms Article169.BQ18.tail_strict
#check Article169.BQ18.weighted_truncation
#print axioms Article169.BQ18.weighted_truncation
#check Article169.BQ18.strict_truncation
#print axioms Article169.BQ18.strict_truncation
#check Article169.BQ19.shifted_lt
#print axioms Article169.BQ19.shifted_lt
#check Article169.BQ19.five
#print axioms Article169.BQ19.five
#check Article169.BQ19.four
#print axioms Article169.BQ19.four
#check Article169.BQ19.credit_eq
#print axioms Article169.BQ19.credit_eq
#check Article169.BQ19.credit_pos
#print axioms Article169.BQ19.credit_pos
#check Article169.BQ19.expense_eq
#print axioms Article169.BQ19.expense_eq
#check Article169.BQ19.correction_nonneg
#print axioms Article169.BQ19.correction_nonneg
#check Article169.BQ19.charge_eq
#print axioms Article169.BQ19.charge_eq
#check Article169.BQ19.window
#print axioms Article169.BQ19.window
#check Article169.BQ19.window_count
#print axioms Article169.BQ19.window_count
#check Article169.BQ19.mass_eq
#print axioms Article169.BQ19.mass_eq
#check Article169.BQ19.signed_count
#print axioms Article169.BQ19.signed_count
#check Article169.BQ19.moment
#print axioms Article169.BQ19.moment
#check Article169.BQ19.premium_bound
#print axioms Article169.BQ19.premium_bound
#check Article169.BQ19.pair_lower
#print axioms Article169.BQ19.pair_lower
#check Article169.BQ19.premium_net
#print axioms Article169.BQ19.premium_net
#check Article169.BQ19.positive_subset
#print axioms Article169.BQ19.positive_subset
#check Article169.BQ19.capped
#print axioms Article169.BQ19.capped
#check Article169.BQ19.positive_eq
#print axioms Article169.BQ19.positive_eq
#check Article169.BQ19.count_with_credit
#print axioms Article169.BQ19.count_with_credit
#check Article169.BQ19.positive_count
#print axioms Article169.BQ19.positive_count
#check Article169.BQ19.count
#print axioms Article169.BQ19.count
#check Article169.BQ19.eventual
#print axioms Article169.BQ19.eventual
#check Article169.BQ19.support_card
#print axioms Article169.BQ19.support_card
#check Article169.BQ19.target
#print axioms Article169.BQ19.target
#check Article169.BQ19.eventual_target
#print axioms Article169.BQ19.eventual_target
#check Article169.BQ20.root_cap
#print axioms Article169.BQ20.root_cap
#check Article169.BQ20.paired_cost
#print axioms Article169.BQ20.paired_cost
#check Article169.BQ20.direct_cost
#print axioms Article169.BQ20.direct_cost
#check Article169.BQ20.no_margin
#print axioms Article169.BQ20.no_margin
#check Article169.BQ20.switch_floor
#print axioms Article169.BQ20.switch_floor
#check Article169.BQ20.switch_gap
#print axioms Article169.BQ20.switch_gap
#check Article169.BQ20.tail
#print axioms Article169.BQ20.tail
#check Article169.BQ20.rank_three
#print axioms Article169.BQ20.rank_three
#check Article169.BQ20.clipped_cover
#print axioms Article169.BQ20.clipped_cover
#check Article169.BQ20.clipped_gap
#print axioms Article169.BQ20.clipped_gap
#check Article169.Side60.centre_nonneg
#print axioms Article169.Side60.centre_nonneg
#check Article169.Side60.payment
#print axioms Article169.Side60.payment
#check Article169.Side60.centre_cost
#print axioms Article169.Side60.centre_cost
#check Article169.Side60.all_cost
#print axioms Article169.Side60.all_cost
#check Article169.Side60.upper
#print axioms Article169.Side60.upper
#check Article169.Side60.deviation
#print axioms Article169.Side60.deviation
#check Article169.Side60.bound_mixed
#print axioms Article169.Side60.bound_mixed
#check Article169.Window60.lower
#print axioms Article169.Window60.lower
#check Article169.Window60.upper
#print axioms Article169.Window60.upper
#check Article169.Window60.eventual
#print axioms Article169.Window60.eventual
#check Article169.Window60.short_count
#print axioms Article169.Window60.short_count
#check Article169.Window60.count
#print axioms Article169.Window60.count
#check Article169.Window60.obstruction
#print axioms Article169.Window60.obstruction
