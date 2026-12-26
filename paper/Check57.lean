import Route57.Anchor57
import Route57.AnchorPrice57
import Route57.Base57
import Route57.Disjoint57
import Route57.G01
import Route57.G02
import Route57.G03
import Route57.G04
import Route57.G05
import Route57.G06
import Route57.G07
import Route57.G08
import Route57.G09
import Route57.G10
import Route57.G11
import Route57.G12
import Route57.G13
import Route57.G14
import Route57.G15
import Route57.G16
import Route57.G17
import Route57.G18
import Route57.G19
import Route57.G20
import Route57.M01
import Route57.M02
import Route57.M03
import Route57.M04
import Route57.M05
import Route57.M06
import Route57.M07
import Route57.M08
import Route57.M09
import Route57.M10
import Route57.M11
import Route57.M12
import Route57.M13
import Route57.M14
import Route57.M15
import Route57.M16
import Route57.M17
import Route57.M18
import Route57.M19
import Route57.Richert57

set_option maxRecDepth 32768
open Article169 Filter Real
#check Article169.AnchorPrice57.scale
#print axioms Article169.AnchorPrice57.scale
#check Article169.AnchorPrice57.band
#print axioms Article169.AnchorPrice57.band
#check Article169.AnchorPrice57.cost
#print axioms Article169.AnchorPrice57.cost
#check Article169.AnchorPrice57.lower
#print axioms Article169.AnchorPrice57.lower
#check Article169.AnchorPrice57.many
#print axioms Article169.AnchorPrice57.many
#check Article169.AnchorPrice57.residual
#print axioms Article169.AnchorPrice57.residual
#check Article169.AnchorPrice57.count
#print axioms Article169.AnchorPrice57.count
#check Article169.AnchorPrice57.eventual
#print axioms Article169.AnchorPrice57.eventual
#check Article169.Disjoint57.large
#print axioms Article169.Disjoint57.large
#check Article169.Disjoint57.properties
#print axioms Article169.Disjoint57.properties
#check Article169.Disjoint57.separate
#print axioms Article169.Disjoint57.separate
#check Article169.Disjoint57.many
#print axioms Article169.Disjoint57.many
#check Article169.Disjoint57.eventual
#print axioms Article169.Disjoint57.eventual
#check Article169.Disjoint57.eventual_count
#print axioms Article169.Disjoint57.eventual_count
#check Article169.Disjoint57.article
#print axioms Article169.Disjoint57.article
#check Article169.BG01.pay_nonneg
#print axioms Article169.BG01.pay_nonneg
#check Article169.BG01.size_lt_iff
#print axioms Article169.BG01.size_lt_iff
#check Article169.BG01.pay_pos_iff
#print axioms Article169.BG01.pay_pos_iff
#check Article169.BG01.pay_eq
#print axioms Article169.BG01.pay_eq
#check Article169.BG01.paid_factors
#print axioms Article169.BG01.paid_factors
#check Article169.BG01.cost_eq
#print axioms Article169.BG01.cost_eq
#check Article169.BG01.cost_nonneg
#print axioms Article169.BG01.cost_nonneg
#check Article169.BG01.marked_nonneg
#print axioms Article169.BG01.marked_nonneg
#check Article169.BG01.sum_cost
#print axioms Article169.BG01.sum_cost
#check Article169.BG01.transpose
#print axioms Article169.BG01.transpose
#check Article169.BG02.sum_size_le
#print axioms Article169.BG02.sum_size_le
#check Article169.BG02.sum_size
#print axioms Article169.BG02.sum_size
#check Article169.BG02.cost_bound
#print axioms Article169.BG02.cost_bound
#check Article169.BG02.score_lt
#print axioms Article169.BG02.score_lt
#check Article169.BG02.vanish
#print axioms Article169.BG02.vanish
#check Article169.BG03.removed
#print axioms Article169.BG03.removed
#check Article169.BG03.interval_lower
#print axioms Article169.BG03.interval_lower
#check Article169.BG03.lower_strong
#print axioms Article169.BG03.lower_strong
#check Article169.BG03.lower
#print axioms Article169.BG03.lower
#check Article169.BG04.pay_le
#print axioms Article169.BG04.pay_le
#check Article169.BG04.upper_sharp
#print axioms Article169.BG04.upper_sharp
#check Article169.BG04.upper
#print axioms Article169.BG04.upper
#check Article169.BG05.obstruction
#print axioms Article169.BG05.obstruction
#check Article169.BG05.high_count
#print axioms Article169.BG05.high_count
#check Article169.BG05.split_nat
#print axioms Article169.BG05.split_nat
#check Article169.BG05.split_exact
#print axioms Article169.BG05.split_exact
#check Article169.BG05.split
#print axioms Article169.BG05.split
#check Article169.BG06.reduced
#print axioms Article169.BG06.reduced
#check Article169.BG06.switch_iff
#print axioms Article169.BG06.switch_iff
#check Article169.BG06.switch_eq
#print axioms Article169.BG06.switch_eq
#check Article169.BG06.uniform_eventual
#print axioms Article169.BG06.uniform_eventual
#check Article169.BG06.switched_error
#print axioms Article169.BG06.switched_error
#check Article169.BG06.density
#print axioms Article169.BG06.density
#check Article169.BG06.row_compare
#print axioms Article169.BG06.row_compare
#check Article169.BG06.row_bound
#print axioms Article169.BG06.row_bound
#check Article169.BG06.reciprocal
#print axioms Article169.BG06.reciprocal
#check Article169.BG06.count
#print axioms Article169.BG06.count
#check Article169.BG06.highB_upper
#print axioms Article169.BG06.highB_upper
#check Article169.BG06.rows_eventual
#print axioms Article169.BG06.rows_eventual
#check Article169.BG06.eventual
#print axioms Article169.BG06.eventual
#check Article169.BG07.zero_eq
#print axioms Article169.BG07.zero_eq
#check Article169.BG07.isolate
#print axioms Article169.BG07.isolate
#check Article169.BG07.F_upper
#print axioms Article169.BG07.F_upper
#check Article169.BG07.factor
#print axioms Article169.BG07.factor
#check Article169.BG07.zero_upper
#print axioms Article169.BG07.zero_upper
#check Article169.BG07.one_strong
#print axioms Article169.BG07.one_strong
#check Article169.BG07.one
#print axioms Article169.BG07.one
#check Article169.BG08.factor_lower
#print axioms Article169.BG08.factor_lower
#check Article169.BG08.error
#print axioms Article169.BG08.error
#check Article169.BG08.lower_transfer
#print axioms Article169.BG08.lower_transfer
#check Article169.BG08.density_lower
#print axioms Article169.BG08.density_lower
#check Article169.BG08.base_lower
#print axioms Article169.BG08.base_lower
#check Article169.BG08.explicit_lower
#print axioms Article169.BG08.explicit_lower
#check Article169.BG08.moments_lower_strong
#print axioms Article169.BG08.moments_lower_strong
#check Article169.BG08.moments_lower
#print axioms Article169.BG08.moments_lower
#check Article169.BG08.moments_eventual
#print axioms Article169.BG08.moments_eventual
#check Article169.BG09.score_le
#print axioms Article169.BG09.score_le
#check Article169.BG09.candidate_sum
#print axioms Article169.BG09.candidate_sum
#check Article169.BG09.candidates
#print axioms Article169.BG09.candidates
#check Article169.BG09.candidate_cases
#print axioms Article169.BG09.candidate_cases
#check Article169.BG09.candidate_cost
#print axioms Article169.BG09.candidate_cost
#check Article169.BG09.balance_dead
#print axioms Article169.BG09.balance_dead
#check Article169.BG09.balance
#print axioms Article169.BG09.balance
#check Article169.BG09.score_rank
#print axioms Article169.BG09.score_rank
#check Article169.BG09.four_neg
#print axioms Article169.BG09.four_neg
#check Article169.BG09.candidates_unconditional
#print axioms Article169.BG09.candidates_unconditional
#check Article169.BG09.balance_dead_unconditional
#print axioms Article169.BG09.balance_dead_unconditional
#check Article169.BG09.balance_unconditional
#print axioms Article169.BG09.balance_unconditional
#check Article169.BG10.moment_lower
#print axioms Article169.BG10.moment_lower
#check Article169.BG10.prime_mass
#print axioms Article169.BG10.prime_mass
#check Article169.BG10.marked_upper
#print axioms Article169.BG10.marked_upper
#check Article169.BG10.upper_sharp
#print axioms Article169.BG10.upper_sharp
#check Article169.BG10.upper
#print axioms Article169.BG10.upper
#check Article169.BG11.least
#print axioms Article169.BG11.least
#check Article169.BG11.partition
#print axioms Article169.BG11.partition
#check Article169.BG11.distribute
#print axioms Article169.BG11.distribute
#check Article169.BG11.band_bound
#print axioms Article169.BG11.band_bound
#check Article169.BG11.due_error
#print axioms Article169.BG11.due_error
#check Article169.BG11.due_upper
#print axioms Article169.BG11.due_upper
#check Article169.BG11.due_eventually
#print axioms Article169.BG11.due_eventually
#check Article169.BG12.rate_nonneg
#print axioms Article169.BG12.rate_nonneg
#check Article169.BG12.rate_le
#print axioms Article169.BG12.rate_le
#check Article169.BG12.rate_zero
#print axioms Article169.BG12.rate_zero
#check Article169.BG12.refund_nonneg
#print axioms Article169.BG12.refund_nonneg
#check Article169.BG12.credit_nonneg
#print axioms Article169.BG12.credit_nonneg
#check Article169.BG12.bill_le
#print axioms Article169.BG12.bill_le
#check Article169.BG12.weighted_hits
#print axioms Article169.BG12.weighted_hits
#check Article169.BG12.weighted_dead
#print axioms Article169.BG12.weighted_dead
#check Article169.BG12.weighted
#print axioms Article169.BG12.weighted
#check Article169.BG12.numeric
#print axioms Article169.BG12.numeric
#check Article169.BG12.budget
#print axioms Article169.BG12.budget
#check Article169.BG12.joint_error
#print axioms Article169.BG12.joint_error
#check Article169.BG12.joint_sharp
#print axioms Article169.BG12.joint_sharp
#check Article169.BG12.joint
#print axioms Article169.BG12.joint
#check Article169.BG12.eventual
#print axioms Article169.BG12.eventual
#check Article169.BG12.signed_gap
#print axioms Article169.BG12.signed_gap
#check Article169.BG13.prime_moment
#print axioms Article169.BG13.prime_moment
#check Article169.BG13.endpoint_saving
#print axioms Article169.BG13.endpoint_saving
#check Article169.BG13.split_corrected
#print axioms Article169.BG13.split_corrected
#check Article169.BG13.count_upper
#print axioms Article169.BG13.count_upper
#check Article169.BG14.insert_band
#print axioms Article169.BG14.insert_band
#check Article169.BG14.high_upper
#print axioms Article169.BG14.high_upper
#check Article169.BG14.improved
#print axioms Article169.BG14.improved
#check Article169.BG15.numeric
#print axioms Article169.BG15.numeric
#check Article169.BG15.pointwise
#print axioms Article169.BG15.pointwise
#check Article169.BG15.integrated
#print axioms Article169.BG15.integrated
#check Article169.BG15.budget_sum
#print axioms Article169.BG15.budget_sum
#check Article169.BG15.prime_mass
#print axioms Article169.BG15.prime_mass
#check Article169.BG15.main_upper
#print axioms Article169.BG15.main_upper
#check Article169.BG15.marked_upper
#print axioms Article169.BG15.marked_upper
#check Article169.BG15.explicit_error
#print axioms Article169.BG15.explicit_error
#check Article169.BG15.bound
#print axioms Article169.BG15.bound
#check Article169.BG15.lower
#print axioms Article169.BG15.lower
#check Article169.BG15.eventual
#print axioms Article169.BG15.eventual
#check Article169.BG16.ordered
#print axioms Article169.BG16.ordered
#check Article169.BG16.recover
#print axioms Article169.BG16.recover
#check Article169.BG16.triple_eq
#print axioms Article169.BG16.triple_eq
#check Article169.BG16.triple_le_sifted
#print axioms Article169.BG16.triple_le_sifted
#check Article169.BG16.exact_hits
#print axioms Article169.BG16.exact_hits
#check Article169.BG16.third
#print axioms Article169.BG16.third
#check Article169.BG16.chen_excess
#print axioms Article169.BG16.chen_excess
#check Article169.BG16.chen_third
#print axioms Article169.BG16.chen_third
#check Article169.BG17.divisors
#print axioms Article169.BG17.divisors
#check Article169.BG17.binomial_moment
#print axioms Article169.BG17.binomial_moment
#check Article169.BG17.moments_eq
#print axioms Article169.BG17.moments_eq
#check Article169.BG17.modulus_le
#print axioms Article169.BG17.modulus_le
#check Article169.BG17.support
#print axioms Article169.BG17.support
#check Article169.BG17.error
#print axioms Article169.BG17.error
#check Article169.BG17.factor
#print axioms Article169.BG17.factor
#check Article169.BG17.sieve_bound
#print axioms Article169.BG17.sieve_bound
#check Article169.BG17.reciprocal
#print axioms Article169.BG17.reciprocal
#check Article169.BG17.ordered
#print axioms Article169.BG17.ordered
#check Article169.BG17.price_le
#print axioms Article169.BG17.price_le
#check Article169.BG17.main_bound
#print axioms Article169.BG17.main_bound
#check Article169.BG17.explicit_error
#print axioms Article169.BG17.explicit_error
#check Article169.BG17.bound
#print axioms Article169.BG17.bound
#check Article169.BG17.eventual
#print axioms Article169.BG17.eventual
#check Article169.BG18.single_score
#print axioms Article169.BG18.single_score
#check Article169.BG18.size_mul
#print axioms Article169.BG18.size_mul
#check Article169.BG18.pair_score
#print axioms Article169.BG18.pair_score
#check Article169.BG18.single_lower
#print axioms Article169.BG18.single_lower
#check Article169.BG18.pair_lower
#print axioms Article169.BG18.pair_lower
#check Article169.BG18.factor_card
#print axioms Article169.BG18.factor_card
#check Article169.BG18.size_lt_one
#print axioms Article169.BG18.size_lt_one
#check Article169.BG18.complement
#print axioms Article169.BG18.complement
#check Article169.BG18.pair_bounds
#print axioms Article169.BG18.pair_bounds
#check Article169.BG18.single_bounds
#print axioms Article169.BG18.single_bounds
#check Article169.BG18.product_lower
#print axioms Article169.BG18.product_lower
#check Article169.BG18.third_bounds
#print axioms Article169.BG18.third_bounds
#check Article169.BG18.low_card
#print axioms Article169.BG18.low_card
#check Article169.BG18.score_eq
#print axioms Article169.BG18.score_eq
#check Article169.BG18.due_split
#print axioms Article169.BG18.due_split
#check Article169.BG18.shared
#print axioms Article169.BG18.shared
#check Article169.BG18.due_highB
#print axioms Article169.BG18.due_highB
#check Article169.BG18.due_highB_numeric
#print axioms Article169.BG18.due_highB_numeric
#check Article169.BG19.clean_sizes
#print axioms Article169.BG19.clean_sizes
#check Article169.BG19.cost_rank
#print axioms Article169.BG19.cost_rank
#check Article169.BG19.clean_rank
#print axioms Article169.BG19.clean_rank
#check Article169.BG19.candidate_rank
#print axioms Article169.BG19.candidate_rank
#check Article169.BG19.factor_floor
#print axioms Article169.BG19.factor_floor
#check Article169.BG19.minFac_gt
#print axioms Article169.BG19.minFac_gt
#check Article169.BG19.rank_three
#print axioms Article169.BG19.rank_three
#check Article169.BG19.cost_low
#print axioms Article169.BG19.cost_low
#check Article169.BG19.two_low
#print axioms Article169.BG19.two_low
#check Article169.BG19.low_eq
#print axioms Article169.BG19.low_eq
#check Article169.BG19.trio_price
#print axioms Article169.BG19.trio_price
#check Article169.BG19.due_expansion
#print axioms Article169.BG19.due_expansion
#check Article169.BG19.refund_support
#print axioms Article169.BG19.refund_support
#check Article169.BG19.due_short
#print axioms Article169.BG19.due_short
#check Article169.BG19.trio_regions
#print axioms Article169.BG19.trio_regions
#check Article169.BG20.triple_counts
#print axioms Article169.BG20.triple_counts
#check Article169.BG20.exact_fourth
#print axioms Article169.BG20.exact_fourth
#check Article169.BG20.append_cost
#print axioms Article169.BG20.append_cost
#check Article169.BG20.fourth_le
#print axioms Article169.BG20.fourth_le
#check Article169.BG20.fourth_sharp
#print axioms Article169.BG20.fourth_sharp
#check Article169.BG20.signed_fourth
#print axioms Article169.BG20.signed_fourth
#check Article169.BG20.signed_gap
#print axioms Article169.BG20.signed_gap
#check Article169.BM01.start_sum
#print axioms Article169.BM01.start_sum
#check Article169.BM01.actual_eq
#print axioms Article169.BM01.actual_eq
#check Article169.BM01.paid_eq
#print axioms Article169.BM01.paid_eq
#check Article169.BM01.side_eq
#print axioms Article169.BM01.side_eq
#check Article169.BM01.sum_side
#print axioms Article169.BM01.sum_side
#check Article169.BM01.mass
#print axioms Article169.BM01.mass
#check Article169.BM02.cost_le_side
#print axioms Article169.BM02.cost_le_side
#check Article169.BM02.side_gt
#print axioms Article169.BM02.side_gt
#check Article169.BM02.vanish
#print axioms Article169.BM02.vanish
#check Article169.BM02.late
#print axioms Article169.BM02.late
#check Article169.BM03.paid
#print axioms Article169.BM03.paid
#check Article169.BM04.point
#print axioms Article169.BM04.point
#check Article169.BM05.high_zero
#print axioms Article169.BM05.high_zero
#check Article169.BM05.survivors_core
#print axioms Article169.BM05.survivors_core
#check Article169.BM05.fits
#print axioms Article169.BM05.fits
#check Article169.BM05.split
#print axioms Article169.BM05.split
#check Article169.BM06.eligible
#print axioms Article169.BM06.eligible
#check Article169.BM07.level_eq
#print axioms Article169.BM07.level_eq
#check Article169.BM07.size
#print axioms Article169.BM07.size
#check Article169.BM08.fiber_card
#print axioms Article169.BM08.fiber_card
#check Article169.BM08.fibers
#print axioms Article169.BM08.fibers
#check Article169.BM08.error
#print axioms Article169.BM08.error
#check Article169.BM09.survivors_subset
#print axioms Article169.BM09.survivors_subset
#check Article169.BM09.mass_clean
#print axioms Article169.BM09.mass_clean
#check Article169.BM09.mass
#print axioms Article169.BM09.mass
#check Article169.BM09.short_subset
#print axioms Article169.BM09.short_subset
#check Article169.BM09.survivors_sum
#print axioms Article169.BM09.survivors_sum
#check Article169.BM09.balance_sharp
#print axioms Article169.BM09.balance_sharp
#check Article169.BM09.balance
#print axioms Article169.BM09.balance
#check Article169.BM10.cap_nonneg
#print axioms Article169.BM10.cap_nonneg
#check Article169.BM10.cap0
#print axioms Article169.BM10.cap0
#check Article169.BM10.factor
#print axioms Article169.BM10.factor
#check Article169.BM10.numeric_sharp
#print axioms Article169.BM10.numeric_sharp
#check Article169.BM10.numeric
#print axioms Article169.BM10.numeric
#check Article169.BM11.split_at
#print axioms Article169.BM11.split_at
#check Article169.BM11.decomposition
#print axioms Article169.BM11.decomposition
#check Article169.BM11.Split.cutoff
#print axioms Article169.BM11.Split.cutoff
#check Article169.BM11.Split.low_pair
#print axioms Article169.BM11.Split.low_pair
#check Article169.BM11.Split.alternative
#print axioms Article169.BM11.Split.alternative
#check Article169.BM11.transfer
#print axioms Article169.BM11.transfer
#check Article169.BM11.bad_three
#print axioms Article169.BM11.bad_three
#check Article169.BM11.charge_three
#print axioms Article169.BM11.charge_three
#check Article169.BM12.outside_nonneg
#print axioms Article169.BM12.outside_nonneg
#check Article169.BM12.debit_nonneg
#print axioms Article169.BM12.debit_nonneg
#check Article169.BM12.net_nonneg
#print axioms Article169.BM12.net_nonneg
#check Article169.BM12.identity
#print axioms Article169.BM12.identity
#check Article169.BM12.multi
#print axioms Article169.BM12.multi
#check Article169.BM12.multi_size
#print axioms Article169.BM12.multi_size
#check Article169.BM12.pair_price
#print axioms Article169.BM12.pair_price
#check Article169.BM12.pair_size
#print axioms Article169.BM12.pair_size
#check Article169.BM12.charge_eq
#print axioms Article169.BM12.charge_eq
#check Article169.BM12.net_total
#print axioms Article169.BM12.net_total
#check Article169.BM12.pair_budget
#print axioms Article169.BM12.pair_budget
#check Article169.BM12.charge_four
#print axioms Article169.BM12.charge_four
#check Article169.BM12.shared
#print axioms Article169.BM12.shared
#check Article169.BM12.chen
#print axioms Article169.BM12.chen
#check Article169.BM13.count
#print axioms Article169.BM13.count
#check Article169.BM13.actual_of_pair
#print axioms Article169.BM13.actual_of_pair
#check Article169.BM13.actual
#print axioms Article169.BM13.actual
#check Article169.BM14.pay_lower
#print axioms Article169.BM14.pay_lower
#check Article169.BM14.side_lower
#print axioms Article169.BM14.side_lower
#check Article169.BM14.quadratic
#print axioms Article169.BM14.quadratic
#check Article169.BM14.nonpos
#print axioms Article169.BM14.nonpos
#check Article169.BM14.multi
#print axioms Article169.BM14.multi
#check Article169.BM14.upper
#print axioms Article169.BM14.upper
#check Article169.BM15.factor
#print axioms Article169.BM15.factor
#check Article169.BM15.numeric
#print axioms Article169.BM15.numeric
#check Article169.BM15.integrated
#print axioms Article169.BM15.integrated
#check Article169.BM15.budget_sum
#print axioms Article169.BM15.budget_sum
#check Article169.BM15.partner_le
#print axioms Article169.BM15.partner_le
#check Article169.BM15.support
#print axioms Article169.BM15.support
#check Article169.BM15.error
#print axioms Article169.BM15.error
#check Article169.BM15.paid_le
#print axioms Article169.BM15.paid_le
#check Article169.BM15.explicit_error
#print axioms Article169.BM15.explicit_error
#check Article169.BM15.bound
#print axioms Article169.BM15.bound
#check Article169.BM15.mass
#print axioms Article169.BM15.mass
#check Article169.BM15.lower
#print axioms Article169.BM15.lower
#check Article169.BM15.eventual
#print axioms Article169.BM15.eventual
#check Article169.BM16.live_clean
#print axioms Article169.BM16.live_clean
#check Article169.BM16.start_eq
#print axioms Article169.BM16.start_eq
#check Article169.BM16.start_card
#print axioms Article169.BM16.start_card
#check Article169.BM16.cost_floor
#print axioms Article169.BM16.cost_floor
#check Article169.BM16.nonpos
#print axioms Article169.BM16.nonpos
#check Article169.BM16.bad_union
#print axioms Article169.BM16.bad_union
#check Article169.BM16.charge_eq
#print axioms Article169.BM16.charge_eq
#check Article169.BM16.live_rows
#print axioms Article169.BM16.live_rows
#check Article169.BM16.multiplicity
#print axioms Article169.BM16.multiplicity
#check Article169.BM16.charge_le
#print axioms Article169.BM16.charge_le
#check Article169.BM16.double_zero
#print axioms Article169.BM16.double_zero
#check Article169.BM16.obstruction
#print axioms Article169.BM16.obstruction
#check Article169.BM17.reciprocal_exact
#print axioms Article169.BM17.reciprocal_exact
#check Article169.BM17.reciprocal_upper
#print axioms Article169.BM17.reciprocal_upper
#check Article169.BM17.anchor_eq
#print axioms Article169.BM17.anchor_eq
#check Article169.BM17.mixed_abs_sum
#print axioms Article169.BM17.mixed_abs_sum
#check Article169.BM17.error
#print axioms Article169.BM17.error
#check Article169.BM17.factor000
#print axioms Article169.BM17.factor000
#check Article169.BM17.main000
#print axioms Article169.BM17.main000
#check Article169.BM17.sieve
#print axioms Article169.BM17.sieve
#check Article169.BM17.explicit000
#print axioms Article169.BM17.explicit000
#check Article169.BM17.bound000
#print axioms Article169.BM17.bound000
#check Article169.BM17.eventual000
#print axioms Article169.BM17.eventual000
#check Article169.BM18.anchor_info
#print axioms Article169.BM18.anchor_info
#check Article169.BM18.exists_good
#print axioms Article169.BM18.exists_good
#check Article169.BM18.start_card
#print axioms Article169.BM18.start_card
#check Article169.BM18.one_anchor
#print axioms Article169.BM18.one_anchor
#check Article169.BM18.sides
#print axioms Article169.BM18.sides
#check Article169.BM18.two_anchors
#print axioms Article169.BM18.two_anchors
#check Article169.BM18.side_iff
#print axioms Article169.BM18.side_iff
#check Article169.BM18.both_iff
#print axioms Article169.BM18.both_iff
#check Article169.BM18.side_bound
#print axioms Article169.BM18.side_bound
#check Article169.BM18.debit_bound
#print axioms Article169.BM18.debit_bound
#check Article169.BM18.remaining_sum
#print axioms Article169.BM18.remaining_sum
#check Article169.BM18.remaining_size
#print axioms Article169.BM18.remaining_size
#check Article169.BM18.further_factor
#print axioms Article169.BM18.further_factor
#check Article169.BM18.remaining_pair
#print axioms Article169.BM18.remaining_pair
#check Article169.BM18.side_counterexample
#print axioms Article169.BM18.side_counterexample
#check Article169.BM19.band_size
#print axioms Article169.BM19.band_size
#check Article169.BM19.start_size
#print axioms Article169.BM19.start_size
#check Article169.BM19.start_pay
#print axioms Article169.BM19.start_pay
#check Article169.BM19.start_subset
#print axioms Article169.BM19.start_subset
#check Article169.BM19.side_eq
#print axioms Article169.BM19.side_eq
#check Article169.BM19.weight_eq
#print axioms Article169.BM19.weight_eq
#check Article169.BM19.boosted_eq
#print axioms Article169.BM19.boosted_eq
#check Article169.BM19.boosted_gain
#print axioms Article169.BM19.boosted_gain
#check Article169.BM19.gain_lower
#print axioms Article169.BM19.gain_lower
#check Article169.BM19.weight_lt_boosted
#print axioms Article169.BM19.weight_lt_boosted
#check Article169.BM19.start_cost
#print axioms Article169.BM19.start_cost
#check Article169.BM19.boosted_multiple
#print axioms Article169.BM19.boosted_multiple
#check Article169.BM19.boosted_lt
#print axioms Article169.BM19.boosted_lt
#check Article169.BM19.boosted_le
#print axioms Article169.BM19.boosted_le
#check Article169.BM19.boosted_negative
#print axioms Article169.BM19.boosted_negative
#check Article169.BM19.gain_upper
#print axioms Article169.BM19.gain_upper
#check Article169.BM19.survivor_gain
#print axioms Article169.BM19.survivor_gain
#check Article169.BM19.boosted_mass
#print axioms Article169.BM19.boosted_mass
#check Article169.BM19.mass_gain_lower
#print axioms Article169.BM19.mass_gain_lower
#check Article169.Richert57.reciprocal
#print axioms Article169.Richert57.reciprocal
#check Article169.Richert57.lower
#print axioms Article169.Richert57.lower
#check Article169.Richert57.many
#print axioms Article169.Richert57.many
#check Article169.Richert57.properties
#print axioms Article169.Richert57.properties
#check Article169.Richert57.regular
#print axioms Article169.Richert57.regular
#check Article169.Richert57.residual
#print axioms Article169.Richert57.residual
#check Article169.Richert57.count
#print axioms Article169.Richert57.count
#check Article169.Richert57.eventual
#print axioms Article169.Richert57.eventual
