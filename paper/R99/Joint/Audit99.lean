import A99N01
import A99N02
import A99N03
import A99N04
import A99N05
import A99N06
import A99N07
import A99N08
import A99N09
import A99N10
import A99N11
import A99N12
import A99N13
import A99N14
import A99N15
import A99N16
import A99N17
import A99N18
import A99N19
import A99N20
import Boundary99
import Count99
import Gap99
import Power99
import Score99
import Unrounded99

set_option autoImplicit false
open Article169

example : GoldbachBelowTwo.b170 = (349999:ℝ) / 500000 := rfl
example (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N < (GoldbachBelowTwo.D 0.908594000613910894 N:ℝ) :=
  Count99.explicit_count N he hn
example (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu 0.908593610002846687 N :=
  Count99.one_plus_1p908593610002846687 N he hn
example (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.52801568504894 ∧ Budget64.rowFee N < 1.52801568504894 ∧
    66.8421169389998 * H N < Budget64.S N :=
  A99N03.fixed_rows N he hn
example (h : ∀ N : ℕ, Even N → threshold ≤ N → Gap99.deficit N ≤ 0) :
    ∀ N : ℕ, Even N → E 7 14000 ≤ N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  Gap99.article h
#print axioms Article169.A99N01.two_orders
#print axioms Article169.A99N01.unbal_iff
#print axioms Article169.A99N01.unbalanced_image
#print axioms Article169.A99N01.unbalanced_exact
#print axioms Article169.A99N01.shell_iff
#print axioms Article169.A99N01.wide_iff
#print axioms Article169.A99N01.shell_exact
#print axioms Article169.A99N01.repeat_image
#print axioms Article169.A99N01.repeat_exact
#print axioms Article169.A99N01.exact_charge
#print axioms Article169.A99N01.tiny
#print axioms Article169.A99N01.square_cap
#print axioms Article169.A99N01.shell_cap
#print axioms Article169.A99N01.power
#print axioms Article169.A99N01.below_delta
#print axioms Article169.A99N01.no_uniform
#print axioms Article169.A99N02.recover
#print axioms Article169.A99N02.ordered
#print axioms Article169.A99N02.unique
#print axioms Article169.A99N02.image_eq
#print axioms Article169.A99N02.charge_eq
#print axioms Article169.A99N02.exact_weight
#print axioms Article169.A99N02.disjoint
#print axioms Article169.A99N02.rank3_count
#print axioms Article169.A99N02.rank3_weighted
#print axioms Article169.A99N02.cell_price
#print axioms Article169.A99N02.ranks
#print axioms Article169.A99N02.margin
#print axioms Article169.A99N03.main_bound
#print axioms Article169.A99N03.slack
#print axioms Article169.A99N03.signed_full
#print axioms Article169.A99N03.shifted_full
#print axioms Article169.A99N03.positive
#print axioms Article169.A99N03.fixed_rows
#print axioms Article169.A99N04.checked
#print axioms Article169.A99N04.geometry
#print axioms Article169.A99N04.support
#print axioms Article169.A99N04.count_bound
#print axioms Article169.A99N04.activated
#print axioms Article169.A99N04.trimmed
#print axioms Article169.A99N05.prime_left
#print axioms Article169.A99N05.no_rebate
#print axioms Article169.A99N05.switched
#print axioms Article169.A99N05.joint
#print axioms Article169.A99N05.net
#print axioms Article169.A99N05.split
#print axioms Article169.A99N05.J07a_untouched
#print axioms Article169.A99N05.clip_bound
#print axioms Article169.A99N05.margin
#print axioms Article169.A99N05.central_of
#print axioms Article169.A99N05.two_margin
#print axioms Article169.A99N06.seven
#print axioms Article169.A99N06.total_bound
#print axioms Article169.A99N06.total_lower
#print axioms Article169.A99N06.multi_row
#print axioms Article169.A99N06.combined
#print axioms Article169.A99N06.lower
#print axioms Article169.A99N06.signed
#print axioms Article169.A99N06.saved_nn
#print axioms Article169.A99N06.chen
#print axioms Article169.A99N06.d12
#print axioms Article169.A99N07.shell_upper
#print axioms Article169.A99N07.tilt_loss
#print axioms Article169.A99N07.cancel
#print axioms Article169.A99N07.rejection_cap
#print axioms Article169.A99N07.rest_cap
#print axioms Article169.A99N07.joint_nn
#print axioms Article169.A99N07.secondary_cap
#print axioms Article169.A99N07.gross_floor
#print axioms Article169.A99N08.wide_eq
#print axioms Article169.A99N08.exact
#print axioms Article169.A99N08.shell_nn
#print axioms Article169.A99N08.floor
#print axioms Article169.A99N08.shell_scale
#print axioms Article169.A99N08.shell_cap
#print axioms Article169.A99N08.tight_double
#print axioms Article169.A99N08.exclusions_cap
#print axioms Article169.A99N08.cap
#print axioms Article169.A99N08.zero
#print axioms Article169.A99N08.single
#print axioms Article169.A99N08.nonnegative
#print axioms Article169.A99N08.baseline
#print axioms Article169.A99N08.remove
#print axioms Article169.A99N08.local_floor
#print axioms Article169.A99N08.forced
#print axioms Article169.A99N09.incidence
#print axioms Article169.A99N09.low_exact
#print axioms Article169.A99N09.row_bound
#print axioms Article169.A99N09.mixed_mass
#print axioms Article169.A99N09.bad_bound
#print axioms Article169.A99N10.shell_scale
#print axioms Article169.A99N10.alternate
#print axioms Article169.A99N10.secondary_le
#print axioms Article169.A99N10.primary_le
#print axioms Article169.A99N10.clipped_bound
#print axioms Article169.A99N10.zero_cap
#print axioms Article169.A99N10.exceptional_abs
#print axioms Article169.A99N10.upper_approx
#print axioms Article169.A99N10.lower_approx
#print axioms Article169.A99N10.unseen_rect
#print axioms Article169.A99N10.zero_unseen
#print axioms Article169.A99N10.mass_eq
#print axioms Article169.A99N10.unseen_l1
#print axioms Article169.A99N10.price_gap
#print axioms Article169.A99N10.thin
#print axioms Article169.A99N10.wide_zero
#print axioms Article169.A99N10.pos_of_rows
#print axioms Article169.A99N10.charged
#print axioms Article169.A99N11.price_capture
#print axioms Article169.A99N11.box_capture
#print axioms Article169.A99N11.shell_capture
#print axioms Article169.A99N11.cancel
#print axioms Article169.A99N11.box_ceiling
#print axioms Article169.A99N11.shell_ceiling
#print axioms Article169.A99N11.ceiling
#print axioms Article169.A99N11.impossible
#print axioms Article169.A99N11.raw_increment
#print axioms Article169.A99N11.supplement_floor
#print axioms Article169.A99N11.prune
#print axioms Article169.A99N11.gain_floor
#print axioms Article169.A99N11.joint_floor
#print axioms Article169.A99N11.exposed_cap
#print axioms Article169.A99N12.shell_difference
#print axioms Article169.A99N12.Fine.small_pairs
#print axioms Article169.A99N12.Fine.prime_cap
#print axioms Article169.A99N12.Fine.local_bound
#print axioms Article169.A99N12.Fine.clipped
#print axioms Article169.A99N12.Fine.rectangle
#print axioms Article169.A99N12.Fine.lifted
#print axioms Article169.A99N12.Fine.offer_bound
#print axioms Article169.A99N12.Fine.reversed
#print axioms Article169.A99N12.Fine.dual_offer
#print axioms Article169.A99N12.Fine.shell_cash_bound
#print axioms Article169.A99N12.shell_exact
#print axioms Article169.A99N12.wide_identity
#print axioms Article169.A99N12.angular_bound
#print axioms Article169.A99N12.cancel_area
#print axioms Article169.A99N12.image_cost
#print axioms Article169.A99N12.shell_small
#print axioms Article169.A99N12.count_angular
#print axioms Article169.A99N12.returns_bound
#print axioms Article169.A99N12.four_tiny
#print axioms Article169.A99N12.exact_loss
#print axioms Article169.A99N12.explicit
#print axioms Article169.A99N13.local_nn
#print axioms Article169.A99N13.signed_partition
#print axioms Article169.A99N13.budget_nn
#print axioms Article169.A99N13.fees
#print axioms Article169.A99N13.diagonal_pos
#print axioms Article169.A99N13.gain_pos
#print axioms Article169.A99N13.pooled
#print axioms Article169.A99N13.rank_eq
#print axioms Article169.A99N13.rank3
#print axioms Article169.A99N14.weight3
#print axioms Article169.A99N14.back_eq
#print axioms Article169.A99N14.rebate_nn
#print axioms Article169.A99N14.rebate_le
#print axioms Article169.A99N14.free_zero
#print axioms Article169.A99N14.first_refund
#print axioms Article169.A99N14.loss_rebate
#print axioms Article169.A99N14.exact_loss
#print axioms Article169.A99N14.loss_upper
#print axioms Article169.A99N14.margin
#print axioms Article169.A99N15.singleton
#print axioms Article169.A99N15.upper
#print axioms Article169.A99N15.plain
#print axioms Article169.A99N15.effective
#print axioms Article169.A99N15.row
#print axioms Article169.A99N15.free
#print axioms Article169.A99N15.anchorless
#print axioms Article169.A99N15.cross
#print axioms Article169.A99N15.savings_nn
#print axioms Article169.A99N15.threshold_bound
#print axioms Article169.A99N15.improvement
#print axioms Article169.A99N15.margin
#print axioms Article169.A99N16.volumes
#print axioms Article169.A99N16.shell_switch
#print axioms Article169.A99N16.narrow
#print axioms Article169.A99N16.wide_price
#print axioms Article169.A99N16.joint
#print axioms Article169.A99N16.to_simple
#print axioms Article169.A99N16.balance
#print axioms Article169.A99N16.recovered_direct
#print axioms Article169.A99N16.rest_direct
#print axioms Article169.A99N17.primary_identity
#print axioms Article169.A99N17.primary_nn
#print axioms Article169.A99N17.secondary_nn
#print axioms Article169.A99N17.clipped_nn
#print axioms Article169.A99N17.wide_identity
#print axioms Article169.A99N17.joint_nn
#print axioms Article169.A99N17.cash_nn
#print axioms Article169.A99N17.fallback
#print axioms Article169.A99N17.shell_account
#print axioms Article169.A99N17.hard_floor
#print axioms Article169.A99N17.compressed
#print axioms Article169.A99N17.zero_bounds
#print axioms Article169.A99N17.partition_price
#print axioms Article169.A99N17.proper
#print axioms Article169.A99N17.singleton_optimal
#print axioms Article169.A99N17.Fine.local_bound
#print axioms Article169.A99N17.Fine.clipped
#print axioms Article169.A99N17.Fine.rectangle
#print axioms Article169.A99N17.Fine.cash
#print axioms Article169.A99N17.Fine.offer_bound
#print axioms Article169.A99N17.Fine.reversed
#print axioms Article169.A99N17.Fine.cut_bound
#print axioms Article169.A99N17.large_scale
#print axioms Article169.A99N17.cost_gap
#print axioms Article169.A99N17.atom_loss
#print axioms Article169.A99N17.cut_zero
#print axioms Article169.A99N17.joint_zero
#print axioms Article169.A99N17.zero_identity
#print axioms Article169.A99N18.four
#print axioms Article169.A99N18.locate
#print axioms Article169.A99N18.unique_b
#print axioms Article169.A99N18.unique_q
#print axioms Article169.A99N18.overlap
#print axioms Article169.A99N18.pair_count
#print axioms Article169.A99N18.upper
#print axioms Article169.A99N18.part_bound
#print axioms Article169.A99N18.reciprocal
#print axioms Article169.A99N18.harmonic
#print axioms Article169.A99N18.angular
#print axioms Article169.A99N18.required_energy
#print axioms Article169.A99N18.required_full
#print axioms Article169.A99N19.exclusions_bound
#print axioms Article169.A99N19.shell_shift
#print axioms Article169.A99N19.reserve_ge
#print axioms Article169.A99N19.earned_eq
#print axioms Article169.A99N19.price_identity
#print axioms Article169.A99N19.priced
#print axioms Article169.A99N19.near_zero
#print axioms Article169.A99N19.rest_bound
#print axioms Article169.A99N20.low_sub
#print axioms Article169.A99N20.side_sub
#print axioms Article169.A99N20.mass_lower
#print axioms Article169.A99N20.raw_lower
#print axioms Article169.A99N20.price
#print axioms Article169.A99N20.lower
#print axioms Article169.A99N20.lower_paid
#print axioms Article169.A99N20.joint
#print axioms Article169.A99N20.d12
#print axioms Article169.Boundary99.saving_eq
#print axioms Article169.Boundary99.cut_bound
#print axioms Article169.Boundary99.face_bound
#print axioms Article169.Boundary99.family_bound
#print axioms Article169.Boundary99.le_best
#print axioms Article169.Boundary99.attained
#print axioms Article169.Boundary99.dominates
#print axioms Article169.Boundary99.best_bound
#print axioms Article169.Boundary99.exact_count
#print axioms Article169.Boundary99.with_exclusions
#print axioms Article169.Boundary99.single
#print axioms Article169.Boundary99.positive_of_cut
#print axioms Article169.Count99.log_cut
#print axioms Article169.Count99.log_pos_cut
#print axioms Article169.Count99.count
#print axioms Article169.Count99.count_pos
#print axioms Article169.Count99.explicit_count
#print axioms Article169.Count99.integer_count
#print axioms Article169.Count99.one_plus_1p908594000613910894
#print axioms Article169.Count99.one_plus_1p908593610002846687
#print axioms Article169.Gap99.pooled
#print axioms Article169.Gap99.rank_margin
#print axioms Article169.Gap99.rank3
#print axioms Article169.Gap99.combined
#print axioms Article169.Gap99.measured
#print axioms Article169.Gap99.positive_of_best
#print axioms Article169.Gap99.article
#print axioms Article169.Gap99.article_of_best
#print axioms Article169.Power99.rejected
#print axioms Article169.Power99.small
#print axioms Article169.Power99.count
#print axioms Article169.Power99.boundary
#print axioms Article169.Power99.rest
#print axioms Article169.Power99.sandwich
#print axioms Article169.Score99.saved_nn
#print axioms Article169.Score99.chen
#print axioms Article169.Score99.d12
#print axioms Article169.Unrounded99.side_nn
#print axioms Article169.Unrounded99.joint_nn
#print axioms Article169.Unrounded99.primary_eq
#print axioms Article169.Unrounded99.identity
#print axioms Article169.Unrounded99.floor
#print axioms Article169.Unrounded99.side_cap
#print axioms Article169.Unrounded99.orientation
#print axioms Article169.Unrounded99.count
#print axioms Article169.Unrounded99.source_bound
#print axioms Article169.Unrounded99.comparison
