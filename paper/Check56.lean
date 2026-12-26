import Route56.Balance56
import Route56.Common56
import Route56.Corners56
import Route56.E01
import Route56.E02
import Route56.E03
import Route56.E04
import Route56.E05
import Route56.E06
import Route56.E07
import Route56.E08
import Route56.E09
import Route56.E10
import Route56.E11
import Route56.E12
import Route56.E13
import Route56.E14
import Route56.E15
import Route56.E16
import Route56.E19
import Route56.F01
import Route56.F04
import Route56.F09
import Route56.F15
import Route56.F17
import Route56.F18
import Route56.F19
import Route56.Graded56
import Route56.Integrated56
import Route56.Reprice56
import Route56.Switch56

set_option maxRecDepth 32768
open Article169 Filter Real
#check Article169.Balance56.graded_point
#print axioms Article169.Balance56.graded_point
#check Article169.Balance56.graded_lower
#print axioms Article169.Balance56.graded_lower
#check Article169.Balance56.finite_numeric
#print axioms Article169.Balance56.finite_numeric
#check Article169.Balance56.finite_joint
#print axioms Article169.Balance56.finite_joint
#check Article169.Balance56.pooled
#print axioms Article169.Balance56.pooled
#check Article169.Balance56.eventual
#print axioms Article169.Balance56.eventual
#check Article169.Balance56.count
#print axioms Article169.Balance56.count
#check Article169.Balance56.eventual_count
#print axioms Article169.Balance56.eventual_count
#check Article169.Balance56.article
#print axioms Article169.Balance56.article
#check Article169.Common56.bounds
#print axioms Article169.Common56.bounds
#check Article169.Common56.rate_bounds
#print axioms Article169.Common56.rate_bounds
#check Article169.Common56.tariff_perm
#print axioms Article169.Common56.tariff_perm
#check Article169.Common56.pair
#print axioms Article169.Common56.pair
#check Article169.Common56.main_bound
#print axioms Article169.Common56.main_bound
#check Article169.Common56.bound
#print axioms Article169.Common56.bound
#check Article169.Corners56.main_bound
#print axioms Article169.Corners56.main_bound
#check Article169.Corners56.density_bound
#print axioms Article169.Corners56.density_bound
#check Article169.Corners56.pair_bound
#print axioms Article169.Corners56.pair_bound
#check Article169.Corners56.lower
#print axioms Article169.Corners56.lower
#check Article169.BE01.numeric_exact
#print axioms Article169.BE01.numeric_exact
#check Article169.BE01.late_price
#print axioms Article169.BE01.late_price
#check Article169.BE01.late_sharp
#print axioms Article169.BE01.late_sharp
#check Article169.BE01.late
#print axioms Article169.BE01.late
#check Article169.BE01.late_eventually
#print axioms Article169.BE01.late_eventually
#check Article169.BE02.F_3124
#print axioms Article169.BE02.F_3124
#check Article169.BE02.factor_upper
#print axioms Article169.BE02.factor_upper
#check Article169.BE02.high_upper_sharp
#print axioms Article169.BE02.high_upper_sharp
#check Article169.BE02.high_upper
#print axioms Article169.BE02.high_upper
#check Article169.BE03.product_lower
#print axioms Article169.BE03.product_lower
#check Article169.BE03.density
#print axioms Article169.BE03.density
#check Article169.BE03.ordinary_lower
#print axioms Article169.BE03.ordinary_lower
#check Article169.BE03.lower
#print axioms Article169.BE03.lower
#check Article169.BE04.density
#print axioms Article169.BE04.density
#check Article169.BE04.buchstab_lower
#print axioms Article169.BE04.buchstab_lower
#check Article169.BE04.shifted
#print axioms Article169.BE04.shifted
#check Article169.BE05.deficit
#print axioms Article169.BE05.deficit
#check Article169.BE05.ordinary_bound
#print axioms Article169.BE05.ordinary_bound
#check Article169.BE05.factor
#print axioms Article169.BE05.factor
#check Article169.BE05.shifted_bound
#print axioms Article169.BE05.shifted_bound
#check Article169.BE05.factor_shifted
#print axioms Article169.BE05.factor_shifted
#check Article169.BE06.dead_subset_base
#print axioms Article169.BE06.dead_subset_base
#check Article169.BE06.highB_restricted
#print axioms Article169.BE06.highB_restricted
#check Article169.BE06.level_eq
#print axioms Article169.BE06.level_eq
#check Article169.BE06.factor_le
#print axioms Article169.BE06.factor_le
#check Article169.BE06.price_le
#print axioms Article169.BE06.price_le
#check Article169.BE06.restricted_le
#print axioms Article169.BE06.restricted_le
#check Article169.BE06.highB_upper
#print axioms Article169.BE06.highB_upper
#check Article169.BE06.count_error
#print axioms Article169.BE06.count_error
#check Article169.BE06.count_82
#print axioms Article169.BE06.count_82
#check Article169.BE06.count_sharp
#print axioms Article169.BE06.count_sharp
#check Article169.BE06.count
#print axioms Article169.BE06.count
#check Article169.BE06.eventual
#print axioms Article169.BE06.eventual
#check Article169.BE07.support
#print axioms Article169.BE07.support
#check Article169.BE07.factor
#print axioms Article169.BE07.factor
#check Article169.BE07.main_bound
#print axioms Article169.BE07.main_bound
#check Article169.BE07.density_bound
#print axioms Article169.BE07.density_bound
#check Article169.BE07.explicit_error
#print axioms Article169.BE07.explicit_error
#check Article169.BE07.bound_strong
#print axioms Article169.BE07.bound_strong
#check Article169.BE07.bound
#print axioms Article169.BE07.bound
#check Article169.BE07.lower
#print axioms Article169.BE07.lower
#check Article169.BE08.admissible
#print axioms Article169.BE08.admissible
#check Article169.BE08.support
#print axioms Article169.BE08.support
#check Article169.BE08.factor
#print axioms Article169.BE08.factor
#check Article169.BE08.reciprocal
#print axioms Article169.BE08.reciprocal
#check Article169.BE08.count_with
#print axioms Article169.BE08.count_with
#check Article169.BE08.band_count_local
#print axioms Article169.BE08.band_count_local
#check Article169.BE08.band_count
#print axioms Article169.BE08.band_count
#check Article169.BE08.split_count
#print axioms Article169.BE08.split_count
#check Article169.BE08.split_numeric
#print axioms Article169.BE08.split_numeric
#check Article169.BE08.band15
#print axioms Article169.BE08.band15
#check Article169.BE08.numeric_exact
#print axioms Article169.BE08.numeric_exact
#check Article169.BE08.label_count
#print axioms Article169.BE08.label_count
#check Article169.BE08.errors
#print axioms Article169.BE08.errors
#check Article169.BE08.singles_upper
#print axioms Article169.BE08.singles_upper
#check Article169.BE08.mass_upper
#print axioms Article169.BE08.mass_upper
#check Article169.BE08.band_count_H
#print axioms Article169.BE08.band_count_H
#check Article169.BE08.singleton15
#print axioms Article169.BE08.singleton15
#check Article169.BE08.saving15
#print axioms Article169.BE08.saving15
#check Article169.BE08.bound
#print axioms Article169.BE08.bound
#check Article169.BE08.lower
#print axioms Article169.BE08.lower
#check Article169.BE08.eventual
#print axioms Article169.BE08.eventual
#check Article169.BE09.graded_with_zero
#print axioms Article169.BE09.graded_with_zero
#check Article169.BE09.short_with_pair_saving
#print axioms Article169.BE09.short_with_pair_saving
#check Article169.BE09.repeated_le_pairs
#print axioms Article169.BE09.repeated_le_pairs
#check Article169.BE09.short_stronger
#print axioms Article169.BE09.short_stronger
#check Article169.BE09.short
#print axioms Article169.BE09.short
#check Article169.BE10.debitPair_bounds
#print axioms Article169.BE10.debitPair_bounds
#check Article169.BE10.common_le_short
#print axioms Article169.BE10.common_le_short
#check Article169.BE10.uniform_le_graded
#print axioms Article169.BE10.uniform_le_graded
#check Article169.BE10.long_graded
#print axioms Article169.BE10.long_graded
#check Article169.BE10.long_sharp
#print axioms Article169.BE10.long_sharp
#check Article169.BE10.long_with_pair_saving
#print axioms Article169.BE10.long_with_pair_saving
#check Article169.BE10.long
#print axioms Article169.BE10.long
#check Article169.BE10.uniform_necessary
#print axioms Article169.BE10.uniform_necessary
#check Article169.BE10.short_rates_fail
#print axioms Article169.BE10.short_rates_fail
#check Article169.BE11.hits_eq
#print axioms Article169.BE11.hits_eq
#check Article169.BE11.switch_eq
#print axioms Article169.BE11.switch_eq
#check Article169.BE11.correction
#print axioms Article169.BE11.correction
#check Article169.BE11.base_lower
#print axioms Article169.BE11.base_lower
#check Article169.BE11.shifted_lower
#print axioms Article169.BE11.shifted_lower
#check Article169.BE11.level0_factor
#print axioms Article169.BE11.level0_factor
#check Article169.BE11.level0_lower
#print axioms Article169.BE11.level0_lower
#check Article169.BE11.root_factor
#print axioms Article169.BE11.root_factor
#check Article169.BE11.ordinary_upper
#print axioms Article169.BE11.ordinary_upper
#check Article169.BE11.level0_numeric
#print axioms Article169.BE11.level0_numeric
#check Article169.BE11.correction_lower
#print axioms Article169.BE11.correction_lower
#check Article169.BE11.correction_eventually
#print axioms Article169.BE11.correction_eventually
#check Article169.BE12.extremal
#print axioms Article169.BE12.extremal
#check Article169.BE12.rate_nonneg
#print axioms Article169.BE12.rate_nonneg
#check Article169.BE12.rate_le
#print axioms Article169.BE12.rate_le
#check Article169.BE12.rate_zero
#print axioms Article169.BE12.rate_zero
#check Article169.BE12.bill_le
#print axioms Article169.BE12.bill_le
#check Article169.BE12.weighted_hits
#print axioms Article169.BE12.weighted_hits
#check Article169.BE12.weighted_dead
#print axioms Article169.BE12.weighted_dead
#check Article169.BE12.weighted
#print axioms Article169.BE12.weighted
#check Article169.BE12.aggregate
#print axioms Article169.BE12.aggregate
#check Article169.BE12.grouped
#print axioms Article169.BE12.grouped
#check Article169.BE12.weighted_upper
#print axioms Article169.BE12.weighted_upper
#check Article169.BE12.active24
#print axioms Article169.BE12.active24
#check Article169.BE12.joint
#print axioms Article169.BE12.joint
#check Article169.BE12.eventual
#print axioms Article169.BE12.eventual
#check Article169.BE13.relative
#print axioms Article169.BE13.relative
#check Article169.BE13.mass_lower
#print axioms Article169.BE13.mass_lower
#check Article169.BE13.price_upper
#print axioms Article169.BE13.price_upper
#check Article169.BE13.count_corrected
#print axioms Article169.BE13.count_corrected
#check Article169.BE13.exclusion
#print axioms Article169.BE13.exclusion
#check Article169.BE13.short_pairs
#print axioms Article169.BE13.short_pairs
#check Article169.BE13.split_corrected
#print axioms Article169.BE13.split_corrected
#check Article169.BE13.count_upper
#print axioms Article169.BE13.count_upper
#check Article169.BE14.band_upper
#print axioms Article169.BE14.band_upper
#check Article169.BE14.weighted_moment
#print axioms Article169.BE14.weighted_moment
#check Article169.BE14.numeric
#print axioms Article169.BE14.numeric
#check Article169.BE14.moment
#print axioms Article169.BE14.moment
#check Article169.BE14.improved_bd12
#print axioms Article169.BE14.improved_bd12
#check Article169.BE14.improved
#print axioms Article169.BE14.improved
#check Article169.BE14.improved_sum
#print axioms Article169.BE14.improved_sum
#check Article169.BE15.secant
#print axioms Article169.BE15.secant
#check Article169.BE15.factor
#print axioms Article169.BE15.factor
#check Article169.BE15.moment
#print axioms Article169.BE15.moment
#check Article169.BE15.band_mass
#print axioms Article169.BE15.band_mass
#check Article169.BE15.numeric
#print axioms Article169.BE15.numeric
#check Article169.BE15.integrated
#print axioms Article169.BE15.integrated
#check Article169.BE15.prime_mass
#print axioms Article169.BE15.prime_mass
#check Article169.BE15.main_upper
#print axioms Article169.BE15.main_upper
#check Article169.BE15.singles_upper
#print axioms Article169.BE15.singles_upper
#check Article169.BE15.singles_of_density
#print axioms Article169.BE15.singles_of_density
#check Article169.BE15.singles
#print axioms Article169.BE15.singles
#check Article169.BE15.lower
#print axioms Article169.BE15.lower
#check Article169.BE15.eventual
#print axioms Article169.BE15.eventual
#check Article169.BE16.bill_eq
#print axioms Article169.BE16.bill_eq
#check Article169.BE16.pair
#print axioms Article169.BE16.pair
#check Article169.BE16.gap
#print axioms Article169.BE16.gap
#check Article169.BE16.enough
#print axioms Article169.BE16.enough
#check Article169.BE16.quadratic
#print axioms Article169.BE16.quadratic
#check Article169.BE16.cost17
#print axioms Article169.BE16.cost17
#check Article169.BE16.switched
#print axioms Article169.BE16.switched
#check Article169.BE16.one_hit
#print axioms Article169.BE16.one_hit
#check Article169.BE16.chen
#print axioms Article169.BE16.chen
#check Article169.BE16.difference
#print axioms Article169.BE16.difference
#check Article169.BE16.signs
#print axioms Article169.BE16.signs
#check Article169.BE16.negative
#print axioms Article169.BE16.negative
#check Article169.BE16.coverless
#print axioms Article169.BE16.coverless
#check Article169.BE19.debitPair_bounds
#print axioms Article169.BE19.debitPair_bounds
#check Article169.BE19.quad_nonneg
#print axioms Article169.BE19.quad_nonneg
#check Article169.BE19.graded_quad_lower
#print axioms Article169.BE19.graded_quad_lower
#check Article169.BE19.graded_lower
#print axioms Article169.BE19.graded_lower
#check Article169.BE19.uniform_le_graded
#print axioms Article169.BE19.uniform_le_graded
#check Article169.BE19.short_eight
#print axioms Article169.BE19.short_eight
#check Article169.BF01.numeric
#print axioms Article169.BF01.numeric
#check Article169.BF01.weighted_budget
#print axioms Article169.BF01.weighted_budget
#check Article169.BF01.weighted
#print axioms Article169.BF01.weighted
#check Article169.BF01.joint_error
#print axioms Article169.BF01.joint_error
#check Article169.BF01.joint_sharp
#print axioms Article169.BF01.joint_sharp
#check Article169.BF01.joint
#print axioms Article169.BF01.joint
#check Article169.BF01.joint_eventually
#print axioms Article169.BF01.joint_eventually
#check Article169.BF04.tariff_perm
#print axioms Article169.BF04.tariff_perm
#check Article169.BF04.pair
#print axioms Article169.BF04.pair
#check Article169.BF09.sum_labels
#print axioms Article169.BF09.sum_labels
#check Article169.BF09.early_labels
#print axioms Article169.BF09.early_labels
#check Article169.BF09.tariff_filter
#print axioms Article169.BF09.tariff_filter
#check Article169.BF09.point
#print axioms Article169.BF09.point
#check Article169.BF09.trans
#print axioms Article169.BF09.trans
#check Article169.BF15.main_bound
#print axioms Article169.BF15.main_bound
#check Article169.BF15.density_bound
#print axioms Article169.BF15.density_bound
#check Article169.BF15.explicit_error
#print axioms Article169.BF15.explicit_error
#check Article169.BF15.bound_strong
#print axioms Article169.BF15.bound_strong
#check Article169.BF15.bound
#print axioms Article169.BF15.bound
#check Article169.BF17.nine
#print axioms Article169.BF17.nine
#check Article169.BF18.ten
#print axioms Article169.BF18.ten
#check Article169.BF18.eleven
#print axioms Article169.BF18.eleven
#check Article169.BF18.long
#print axioms Article169.BF18.long
#check Article169.BF19.labels_sublistsLen
#print axioms Article169.BF19.labels_sublistsLen
#check Article169.BF19.marks_eq
#print axioms Article169.BF19.marks_eq
#check Article169.BF19.mark_sum
#print axioms Article169.BF19.mark_sum
#check Article169.BF19.trans
#print axioms Article169.BF19.trans
#check Article169.Graded56.bounds
#print axioms Article169.Graded56.bounds
#check Article169.Graded56.rate_bounds
#print axioms Article169.Graded56.rate_bounds
#check Article169.Graded56.dominates
#print axioms Article169.Graded56.dominates
#check Article169.Graded56.short
#print axioms Article169.Graded56.short
#check Article169.Integrated56.root
#print axioms Article169.Integrated56.root
#check Article169.Integrated56.ordinary_count
#print axioms Article169.Integrated56.ordinary_count
#check Article169.Integrated56.price
#print axioms Article169.Integrated56.price
#check Article169.Integrated56.product
#print axioms Article169.Integrated56.product
#check Article169.Integrated56.budget
#print axioms Article169.Integrated56.budget
#check Article169.Integrated56.corrected
#print axioms Article169.Integrated56.corrected
#check Article169.Integrated56.uniform_lower
#print axioms Article169.Integrated56.uniform_lower
#check Article169.Reprice56.rate_bounds
#print axioms Article169.Reprice56.rate_bounds
#check Article169.Reprice56.charged
#print axioms Article169.Reprice56.charged
#check Article169.Reprice56.numeric
#print axioms Article169.Reprice56.numeric
#check Article169.Reprice56.scalar_cap
#print axioms Article169.Reprice56.scalar_cap
#check Article169.Reprice56.band
#print axioms Article169.Reprice56.band
#check Article169.Reprice56.upper
#print axioms Article169.Reprice56.upper
#check Article169.Switch56.point
#print axioms Article169.Switch56.point
#check Article169.Switch56.trans
#print axioms Article169.Switch56.trans
#check Article169.Switch56.ledger
#print axioms Article169.Switch56.ledger
#check Article169.Switch56.lower
#print axioms Article169.Switch56.lower
#check Article169.Switch56.pooled
#print axioms Article169.Switch56.pooled
#check Article169.Switch56.all_three
#print axioms Article169.Switch56.all_three
#check Article169.Switch56.count
#print axioms Article169.Switch56.count
#check Article169.Switch56.eventual_count
#print axioms Article169.Switch56.eventual_count
