import Close75
import Count75
import Incidence75
import Moment75
import Next75A01
import Next75A02
import Next75A03
import Next75A04
import Next75A05
import Next75A06
import Next75A07
import Next75A08
import Next75A09
import Next75A10
import Next75A11
import Next75A12
import Next75A13
import Next75A14
import Next75A15
import Next75A16
import Next75A17
import Next75A18
import Next75A19
import Next75A20
import Pool75
import Rank75
import Side75A01
import Side75A02
import Side75A03
import Side75A04
import Side75A05
import Side75A06
import Side75A07
import Side75A08
import Side75A09
import Side75A10
import Side75A11
import Side75A12
import Side75A13
import Side75A14
import Side75A15
import Side75A16
import Side75A17
import Side75A18
import Side75A19
import Side75A20

set_option autoImplicit false
open Filter Article169

example : GoldbachBelowTwo.b170 = (349999:ℝ) / 500000 := rfl

example : ∀ᶠ N : ℕ in atTop, Even N →
    65.04547779206312064896 * H N < Budget64.S N ∧
    Joint.Pooled N 1.627828970989860749 ∧ Budget64.rowFee N ≤ 1.627828970989860749 ∧
    Joint.Pooled N 1.699998 := Pool75.eventual

example (h : ∀ N : ℕ, Even N → threshold ≤ N → Close75.Remaining N) :
    ∀ N : ℕ, Even N → E 7 14000 ≤ N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  Close75.printed h

#print axioms Article169.Close75.remove_edges
#print axioms Article169.Close75.mid_count
#print axioms Article169.Close75.isolated
#print axioms Article169.Close75.point
#print axioms Article169.Close75.printed
#print axioms Article169.Close75.public_point
#print axioms Article169.Close75.obstruction
#print axioms Article169.Count75.gain_nonneg
#print axioms Article169.Count75.outer
#print axioms Article169.Count75.tail_count
#print axioms Article169.Count75.low_count
#print axioms Article169.Count75.joint
#print axioms Article169.Count75.eventual
#print axioms Article169.Incidence75.aggregate
#print axioms Article169.Moment75.mixed_lower
#print axioms Article169.Next75A01.missed_nonneg
#print axioms Article169.Next75A01.second_saved
#print axioms Article169.Next75A01.second
#print axioms Article169.Next75A01.joint_saved
#print axioms Article169.Next75A01.joint_upper
#print axioms Article169.Next75A01.short_upper
#print axioms Article169.Next75A01.tail_upper
#print axioms Article169.Next75A01.eventual
#print axioms Article169.Next75A01.sieve_floor
#print axioms Article169.Next75A01.of_retention
#print axioms Article169.Next75A01.eventual_of_retention
#print axioms Article169.Next75A02.lower004
#print axioms Article169.Next75A02.budget4
#print axioms Article169.Next75A02.late_floor
#print axioms Article169.Next75A02.paid_rows
#print axioms Article169.Next75A02.two
#print axioms Article169.Next75A02.fit4
#print axioms Article169.Next75A02.point
#print axioms Article169.Next75A02.aggregate
#print axioms Article169.Next75A02.mixed
#print axioms Article169.Next75A02.mixed_panel
#print axioms Article169.Next75A02.gain_lower
#print axioms Article169.Next75A02.analytic
#print axioms Article169.Next75A02.outside_lower
#print axioms Article169.Next75A02.pairRows_le
#print axioms Article169.Next75A02.signed
#print axioms Article169.Next75A02.gain_le_three
#print axioms Article169.Next75A02.pairRows_lower
#print axioms Article169.Next75A02.two_le
#print axioms Article169.Next75A02.outside_signed
#print axioms Article169.Next75A02.ranks_panel
#print axioms Article169.Next75A02.floor_count
#print axioms Article169.Next75A02.joint
#print axioms Article169.Next75A03.mass_lower
#print axioms Article169.Next75A03.row
#print axioms Article169.Next75A03.rebate_pos
#print axioms Article169.Next75A03.row_numeric
#print axioms Article169.Next75A03.rectangle
#print axioms Article169.Next75A03.split
#print axioms Article169.Next75A03.suffix456
#print axioms Article169.Next75A03.suffix455
#print axioms Article169.Next75A03.suffix454
#print axioms Article169.Next75A03.suffix452
#print axioms Article169.Next75A03.suffix45
#print axioms Article169.Next75A03.suffix4475
#print axioms Article169.Next75A03.suffix44
#print axioms Article169.Next75A03.suffix392
#print axioms Article169.Next75A03.saving_nonneg
#print axioms Article169.Next75A03.tail_le
#print axioms Article169.Next75A03.tail392
#print axioms Article169.Next75A03.tail4475
#print axioms Article169.Next75A03.count4475
#print axioms Article169.Next75A04.mass
#print axioms Article169.Next75A04.strip
#print axioms Article169.Next75A04.priced
#print axioms Article169.Next75A04.saving
#print axioms Article169.Next75A05.two_forms
#print axioms Article169.Next75A05.row
#print axioms Article169.Next75A05.triangle_mass
#print axioms Article169.Next75A05.switched
#print axioms Article169.Next75A05.numerical
#print axioms Article169.Next75A05.high_corner
#print axioms Article169.Next75A05.full_switched
#print axioms Article169.Next75A05.high_bound
#print axioms Article169.Next75A05.outside_bound
#print axioms Article169.Next75A05.high_terminal
#print axioms Article169.Next75A05.tail_bound
#print axioms Article169.Next75A06.cap_bounds
#print axioms Article169.Next75A06.edge_pos
#print axioms Article169.Next75A06.edge_le
#print axioms Article169.Next75A06.rate_pos
#print axioms Article169.Next75A06.signed_exact
#print axioms Article169.Next75A06.signed_point
#print axioms Article169.Next75A06.row_negative
#print axioms Article169.Next75A06.signed_split
#print axioms Article169.Next75A06.low_le
#print axioms Article169.Next75A06.signed_le
#print axioms Article169.Next75A06.high_fibres
#print axioms Article169.Next75A06.signed_counts
#print axioms Article169.Next75A06.panel_exact
#print axioms Article169.Next75A06.panel_point
#print axioms Article169.Next75A06.surplus_pos
#print axioms Article169.Next75A06.five_uniform
#print axioms Article169.Next75A06.signed_card
#print axioms Article169.Next75A06.panel_counts_eq
#print axioms Article169.Next75A06.high_aggregate
#print axioms Article169.Next75A06.reserve
#print axioms Article169.Next75A06.analytic
#print axioms Article169.Next75A06.saving_ge_counts
#print axioms Article169.Next75A06.signed_panel
#print axioms Article169.Next75A06.debit
#print axioms Article169.Next75A06.floor_count
#print axioms Article169.Next75A06.staircase_le
#print axioms Article169.Next75A06.staircase_ge
#print axioms Article169.Next75A06.rankSteps_eq
#print axioms Article169.Next75A06.signed_staircase
#print axioms Article169.Next75A06.saving_staircase
#print axioms Article169.Next75A06.signed_panel_counts
#print axioms Article169.Next75A06.model_best
#print axioms Article169.Next75A06.signed_optimal
#print axioms Article169.Next75A06.panel_optimal
#print axioms Article169.Next75A06.model_point
#print axioms Article169.Next75A06.model_iff
#print axioms Article169.Next75A06.panelCounts_explicit
#print axioms Article169.Next75A07.point
#print axioms Article169.Next75A07.switch
#print axioms Article169.Next75A07.orient
#print axioms Article169.Next75A07.union_le
#print axioms Article169.Next75A07.split
#print axioms Article169.Next75A07.union_weighted
#print axioms Article169.Next75A07.full_weighted
#print axioms Article169.Next75A07.start_lt
#print axioms Article169.Next75A07.front_zero
#print axioms Article169.Next75A07.full_pairs
#print axioms Article169.Next75A07.tail_pairs
#print axioms Article169.Next75A07.weight_le_one
#print axioms Article169.Next75A07.unit_saving
#print axioms Article169.Next75A07.corner_saving
#print axioms Article169.Next75A07.thin_saving
#print axioms Article169.Next75A07.discounted
#print axioms Article169.Next75A07.bill_discount
#print axioms Article169.Next75A07.strict_bill
#print axioms Article169.Next75A07.progression
#print axioms Article169.Next75A07.divisor_bound
#print axioms Article169.Next75A07.full_divisors
#print axioms Article169.Next75A07.tail_divisors
#print axioms Article169.Next75A07.divisor_discount
#print axioms Article169.Next75A07.strict_divisor
#print axioms Article169.Next75A07.inclusion_divisors
#print axioms Article169.Next75A07.tail_discount
#print axioms Article169.Next75A07.count_divisors
#print axioms Article169.Next75A07.hybrid
#print axioms Article169.Next75A07.strict_full
#print axioms Article169.Next75A08.factors
#print axioms Article169.Next75A08.unique
#print axioms Article169.Next75A08.toll_le
#print axioms Article169.Next75A08.recover
#print axioms Article169.Next75A08.one_cell
#print axioms Article169.Next75A08.row_le_one
#print axioms Article169.Next75A08.clean_row
#print axioms Article169.Next75A08.transpose
#print axioms Article169.Next75A08.exact_gap
#print axioms Article169.Next75A08.upper
#print axioms Article169.Next75A08.quantitative
#print axioms Article169.Next75A08.partition
#print axioms Article169.Next75A08.small_side
#print axioms Article169.Next75A08.full
#print axioms Article169.Next75A08.select_side
#print axioms Article169.Next75A08.disjoint_count
#print axioms Article169.Next75A08.credit_nonneg
#print axioms Article169.Next75A08.alternate
#print axioms Article169.Next75A08.shared_low
#print axioms Article169.Next75A08.one_side
#print axioms Article169.Next75A08.ordered_upper
#print axioms Article169.Next75A08.exact_ordered_gap
#print axioms Article169.Next75A08.global_upper
#print axioms Article169.Next75A08.floor
#print axioms Article169.Next75A08.peak_exact
#print axioms Article169.Next75A08.four_upper
#print axioms Article169.Next75A09.count
#print axioms Article169.Next75A09.no_fee
#print axioms Article169.Next75A09.weight_eq
#print axioms Article169.Next75A09.segment_bound
#print axioms Article169.Next75A09.weighted_segment
#print axioms Article169.Next75A09.double_layer
#print axioms Article169.Next75A09.quadratic
#print axioms Article169.Next75A09.weighted_quadratic
#print axioms Article169.Next75A09.extend_wedge
#print axioms Article169.Next75A09.wedge_quad
#print axioms Article169.Next75A09.triangle
#print axioms Article169.Next75A09.wedge_tri
#print axioms Article169.Next75A10.budget
#print axioms Article169.Next75A10.nonneg
#print axioms Article169.Next75A10.ranks
#print axioms Article169.Next75A10.credits_nonneg
#print axioms Article169.Next75A10.high
#print axioms Article169.Next75A10.bill
#print axioms Article169.Next75A10.eventual_count
#print axioms Article169.Next75A11.ordered_eq
#print axioms Article169.Next75A11.true_anchor
#print axioms Article169.Next75A11.isolation
#print axioms Article169.Next75A11.analytic
#print axioms Article169.Next75A11.fee_credit
#print axioms Article169.Next75A11.priced
#print axioms Article169.Next75A11.saved_nonneg
#print axioms Article169.Next75A11.free
#print axioms Article169.Next75A11.ramp_bound
#print axioms Article169.Next75A11.front_bound
#print axioms Article169.Next75A11.rank_three
#print axioms Article169.Next75A11.common
#print axioms Article169.Next75A12.radius_le
#print axioms Article169.Next75A12.bmor_start
#print axioms Article169.Next75A12.bmor_obstruction
#print axioms Article169.Next75A12.low_point
#print axioms Article169.Next75A12.low_cost
#print axioms Article169.Next75A12.odd_cost
#print axioms Article169.Next75A12.full_odd_cost
#print axioms Article169.Next75A12.floor_target
#print axioms Article169.Next75A12.high_cost
#print axioms Article169.Next75A12.combine
#print axioms Article169.Next75A12.sampled
#print axioms Article169.Next75A12.per_modulus
#print axioms Article169.Next75A12.ratio_iff
#print axioms Article169.Next75A12.cutoff_iff
#print axioms Article169.Next75A12.exponent_two_iff
#print axioms Article169.Next75A12.uniform_iff
#print axioms Article169.Next75A12.of_power
#print axioms Article169.Next75A12.from_cutoff
#print axioms Article169.Next75A12.cap_obstruction
#print axioms Article169.Next75A12.tower_ratio
#print axioms Article169.Next75A12.near_two
#print axioms Article169.Next75A12.all_moduli
#print axioms Article169.Next75A13.mixed_lower
#print axioms Article169.Next75A14.pair_bound
#print axioms Article169.Next75A14.clean_lower
#print axioms Article169.Next75A14.normalized_lower
#print axioms Article169.Next75A14.positive
#print axioms Article169.Next75A14.short_raw
#print axioms Article169.Next75A14.ranks
#print axioms Article169.Next75A14.rank_floor
#print axioms Article169.Next75A14.floor_count
#print axioms Article169.Next75A14.joint
#print axioms Article169.Next75A15.upper0011
#print axioms Article169.Next75A15.one_le_side
#print axioms Article169.Next75A15.isolate
#print axioms Article169.Next75A15.single_lower
#print axioms Article169.Next75A15.collision_lower
#print axioms Article169.Next75A15.gain
#print axioms Article169.Next75A15.floor011
#print axioms Article169.Next75A15.of_lower011
#print axioms Article169.Next75A16.sizes
#print axioms Article169.Next75A16.tangent
#print axioms Article169.Next75A16.finite
#print axioms Article169.Next75A16.scalar
#print axioms Article169.Next75A16.optimal
#print axioms Article169.Next75A16.increment
#print axioms Article169.Next75A16.point
#print axioms Article169.Next75A16.mixed_panel
#print axioms Article169.Next75A16.ranks_panel
#print axioms Article169.Next75A16.floor_count
#print axioms Article169.Next75A16.eventual_floor
#print axioms Article169.Next75A16.joint
#print axioms Article169.Next75A17.joint_error
#print axioms Article169.Next75A17.pure_bounds
#print axioms Article169.Next75A17.directional
#print axioms Article169.Next75A17.tradeoff
#print axioms Article169.Next75A17.finite
#print axioms Article169.Next75A17.floor
#print axioms Article169.Next75A18.shared
#print axioms Article169.Next75A18.analytic
#print axioms Article169.Next75A18.split
#print axioms Article169.Next75A18.tail_upper
#print axioms Article169.Next75A18.eventual
#print axioms Article169.Next75A18.partition
#print axioms Article169.Next75A18.debit
#print axioms Article169.Next75A18.count
#print axioms Article169.Next75A18.eventual_count
#print axioms Article169.Next75A18.obstruction
#print axioms Article169.Next75A19.mixed_lower_log
#print axioms Article169.Next75A19.mixed_lower
#print axioms Article169.Next75A20.exc_bounds
#print axioms Article169.Next75A20.short_unit
#print axioms Article169.Next75A20.single_net
#print axioms Article169.Next75A20.outside_net
#print axioms Article169.Next75A20.exact_balance
#print axioms Article169.Next75A20.budget_iff
#print axioms Article169.Next75A20.necessary_short
#print axioms Article169.Next75A20.Model.supported
#print axioms Article169.Next75A20.Model.parity_trade
#print axioms Article169.Next75A20.Model.dual_gap
#print axioms Article169.Next75A20.four_window
#print axioms Article169.Next75A20.short_window
#print axioms Article169.Next75A20.conditional_identity
#print axioms Article169.Next75A20.ordered_odd
#print axioms Article169.Next75A20.conditional_floor
#print axioms Article169.Pool75.nonneg
#print axioms Article169.Pool75.explicit_sieve
#print axioms Article169.Pool75.explicit_count
#print axioms Article169.Pool75.floor
#print axioms Article169.Pool75.pooled_of_error
#print axioms Article169.Pool75.lower
#print axioms Article169.Pool75.pooled
#print axioms Article169.Pool75.eventual
#print axioms Article169.Rank75.priced
#print axioms Article169.Rank75.nonneg
#print axioms Article169.Rank75.before
#print axioms Article169.Rank75.floor_count
#print axioms Article169.Rank75.rank_bound
#print axioms Article169.Rank75.signed
#print axioms Article169.Side75A01.strip_upper
#print axioms Article169.Side75A01.tail_upper
#print axioms Article169.Side75A02.polynomial
#print axioms Article169.Side75A02.per_prime
#print axioms Article169.Side75A02.saved
#print axioms Article169.Side75A02.analytic
#print axioms Article169.Side75A02.optimal
#print axioms Article169.Side75A02.price
#print axioms Article169.Side75A02.floor_count
#print axioms Article169.Side75A02.gain
#print axioms Article169.Side75A02.eventual_gain
#print axioms Article169.Side75A02.combined_ratio
#print axioms Article169.Side75A02.combined_point
#print axioms Article169.Side75A02.combined
#print axioms Article169.Side75A02.combined_ranks
#print axioms Article169.Side75A02.combined_floor
#print axioms Article169.Side75A02.joint
#print axioms Article169.Side75A03.floor_lt
#print axioms Article169.Side75A03.floor_gt
#print axioms Article169.Side75A03.geometry
#print axioms Article169.Side75A03.lower_of_mass
#print axioms Article169.Side75A03.cut_order
#print axioms Article169.Side75A03.edge_eq
#print axioms Article169.Side75A03.edge_lower
#print axioms Article169.Side75A03.edge_gap
#print axioms Article169.Side75A03.actual_le
#print axioms Article169.Side75A03.tail_le
#print axioms Article169.Side75A03.common
#print axioms Article169.Side75A03.priced
#print axioms Article169.Side75A03.cost_le
#print axioms Article169.Side75A03.price
#print axioms Article169.Side75A03.lower
#print axioms Article169.Side75A03.edge_iff
#print axioms Article169.Side75A03.switch
#print axioms Article169.Side75A03.confinement
#print axioms Article169.Side75A03.high_switch
#print axioms Article169.Side75A03.tail_split
#print axioms Article169.Side75A03.edge_size_iff
#print axioms Article169.Side75A03.third_gap
#print axioms Article169.Side75A04.strip
#print axioms Article169.Side75A04.priced
#print axioms Article169.Side75A05.residue_one
#print axioms Article169.Side75A05.switch_card
#print axioms Article169.Side75A05.high_eq
#print axioms Article169.Side75A05.anchors_subset
#print axioms Article169.Side75A05.high_le
#print axioms Article169.Side75A05.tail_le
#print axioms Article169.Side75A05.outside_slice_le
#print axioms Article169.Side75A05.tail_slice
#print axioms Article169.Side75A06.cap_bounds
#print axioms Article169.Side75A06.bonus_gt
#print axioms Article169.Side75A06.clipped_mass
#print axioms Article169.Side75A06.row_bonus
#print axioms Article169.Side75A06.side_bonus
#print axioms Article169.Side75A06.surplus_lower
#print axioms Article169.Side75A06.surplus_strict
#print axioms Article169.Side75A06.side_lt
#print axioms Article169.Side75A06.joint_cap
#print axioms Article169.Side75A06.hits_le_two
#print axioms Article169.Side75A06.surplus_cap
#print axioms Article169.Side75A06.weight_cap
#print axioms Article169.Side75A06.weight_lt
#print axioms Article169.Side75A06.double_cap
#print axioms Article169.Side75A06.double_bonus
#print axioms Article169.Side75A06.credit_eq
#print axioms Article169.Side75A06.surplus_credit
#print axioms Article169.Side75A06.surplus_credit_strict
#print axioms Article169.Side75A06.rank_four_fee
#print axioms Article169.Side75A06.price
#print axioms Article169.Side75A06.floor_count
#print axioms Article169.Side75A06.relative_bonus
#print axioms Article169.Side75A06.credit_le_best
#print axioms Article169.Side75A06.best_le_surplus
#print axioms Article169.Side75A06.fee_weighted
#print axioms Article169.Side75A06.floor_best
#print axioms Article169.Side75A06.surplus_upper
#print axioms Article169.Side75A07.cutoff
#print axioms Article169.Side75A07.exact_count
#print axioms Article169.Side75A07.cover
#print axioms Article169.Side75A07.charge
#print axioms Article169.Side75A07.union_eq
#print axioms Article169.Side75A07.inclusion_exclusion
#print axioms Article169.Side75A07.rank_three
#print axioms Article169.Side75A07.ordered_outside
#print axioms Article169.Side75A07.tail_charge
#print axioms Article169.Side75A08.endpoints
#print axioms Article169.Side75A08.point
#print axioms Article169.Side75A08.gain_floor
#print axioms Article169.Side75A08.joint
#print axioms Article169.Side75A08.minimize
#print axioms Article169.Side75A08.rank_four
#print axioms Article169.Side75A08.debit
#print axioms Article169.Side75A08.rank_four_sharp
#print axioms Article169.Side75A09.row_eq
#print axioms Article169.Side75A09.support
#print axioms Article169.Side75A09.weighted
#print axioms Article169.Side75A09.core_count
#print axioms Article169.Side75A09.bridge
#print axioms Article169.Side75A09.improved_edge
#print axioms Article169.Side75A09.window
#print axioms Article169.Side75A09.core_eq
#print axioms Article169.Side75A09.wedge_chart
#print axioms Article169.Side75A09.paid
#print axioms Article169.Side75A09.cut_le
#print axioms Article169.Side75A09.chart_paid
#print axioms Article169.Side75A09.weighted_error
#print axioms Article169.Side75A10.extra_bound
#print axioms Article169.Side75A10.tariff_bound
#print axioms Article169.Side75A10.chargedGain_nonneg
#print axioms Article169.Side75A10.seven
#print axioms Article169.Side75A10.credits_nonneg
#print axioms Article169.Side75A10.high
#print axioms Article169.Side75A10.bill
#print axioms Article169.Side75A10.eventual_high
#print axioms Article169.Side75A10.eventual_count
#print axioms Article169.Side75A10.chargedGain_eq
#print axioms Article169.Side75A10.obstruction
#print axioms Article169.Side75A11.recover_anchor
#print axioms Article169.Side75A11.dominates
#print axioms Article169.Side75A11.strip_gain
#print axioms Article169.Side75A11.actual_eq
#print axioms Article169.Side75A11.active_envelope
#print axioms Article169.Side75A11.signed_gain
#print axioms Article169.Side75A11.joint_gain
#print axioms Article169.Side75A11.mass_pos
#print axioms Article169.Side75A11.half_gain
#print axioms Article169.Side75A11.short_gain
#print axioms Article169.Side75A11.discount_ceiling
#print axioms Article169.Side75A12.transfer
#print axioms Article169.Side75A12.interpolate
#print axioms Article169.Side75A12.early
#print axioms Article169.Side75A12.interior_mass
#print axioms Article169.Side75A12.separated_error
#print axioms Article169.Side75A12.grid_size
#print axioms Article169.Side75A12.sampled_error
#print axioms Article169.Side75A12.pooled
#print axioms Article169.Side75A12.exponent_range
#print axioms Article169.Side75A12.absorb
#print axioms Article169.Side75A12.window_sampled
#print axioms Article169.Side75A12.tower_error
#print axioms Article169.Side75A12.weaken_cut
#print axioms Article169.Side75A12.weaken_prefix
#print axioms Article169.Side75A12.eventually_sampled
#print axioms Article169.Side75A13.mixed_lower
#print axioms Article169.Side75A14.pair_bound
#print axioms Article169.Side75A14.clean_lower
#print axioms Article169.Side75A14.normalized_lower
#print axioms Article169.Side75A14.positive
#print axioms Article169.Side75A14.short_raw
#print axioms Article169.Side75A14.ranks
#print axioms Article169.Side75A14.rank_floor
#print axioms Article169.Side75A14.floor_count
#print axioms Article169.Side75A14.joint
#print axioms Article169.Side75A15.lowSpill_zero
#print axioms Article169.Side75A15.short_no_side
#print axioms Article169.Side75A15.split_hits
#print axioms Article169.Side75A15.rank_refund
#print axioms Article169.Side75A15.positive_at_most_one
#print axioms Article169.Side75A15.exact_support
#print axioms Article169.Side75A15.collision_refund
#print axioms Article169.Side75A15.unused_refund
#print axioms Article169.Side75A15.debit_bounds
#print axioms Article169.Side75A15.panel_floor
#print axioms Article169.Side75A15.joint_floor
#print axioms Article169.Side75A15.active_count
#print axioms Article169.Side75A15.strict_panel
#print axioms Article169.Side75A15.eventual_refund
#print axioms Article169.Side75A15.eventual_count
#print axioms Article169.Side75A16.finite
#print axioms Article169.Side75A16.optimal
#print axioms Article169.Side75A16.optimal_panel
#print axioms Article169.Side75A16.mixed
#print axioms Article169.Side75A16.mixed_panel
#print axioms Article169.Side75A16.spill
#print axioms Article169.Side75A16.rank_floor
#print axioms Article169.Side75A16.ranks_panel
#print axioms Article169.Side75A16.floor_count
#print axioms Article169.Side75A16.eventual_floor
#print axioms Article169.Side75A16.joint
#print axioms Article169.Side75A17.finite
#print axioms Article169.Side75A17.count_with_bill
#print axioms Article169.Side75A17.joint
#print axioms Article169.Side75A18.fee_switch
#print axioms Article169.Side75A18.analytic
#print axioms Article169.Side75A18.erase_cut
#print axioms Article169.Side75A18.eventual
#print axioms Article169.Side75A19.fee_upper
#print axioms Article169.Side75A19.fee_price
#print axioms Article169.Side75A19.two
#print axioms Article169.Side75A19.saved
#print axioms Article169.Side75A19.high_subset
#print axioms Article169.Side75A19.rank_credit
#print axioms Article169.Side75A19.additive
#print axioms Article169.Side75A19.analytic
#print axioms Article169.Side75A19.floor_count
#print axioms Article169.Side75A19.split_early
#print axioms Article169.Side75A19.from_early
#print axioms Article169.Side75A19.active_cap
#print axioms Article169.Side75A19.early_upper
#print axioms Article169.Side75A19.unused_from_upper
#print axioms Article169.Side75A20.witness
#print axioms Article169.Side75A20.four
#print axioms Article169.Side75A20.ordered_floor
#print axioms Article169.Side75A20.debit_signed
#print axioms Article169.Side75A20.signed_floor
#print axioms Article169.Side75A20.joint_test
