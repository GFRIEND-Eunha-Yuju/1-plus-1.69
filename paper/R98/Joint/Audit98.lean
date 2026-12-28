import A98N01
import A98N02
import A98N03
import A98N04
import A98N05
import A98N06
import A98N07
import A98N08
import A98N09
import A98N10
import A98N11
import A98N12
import A98N13
import A98N14
import A98N15
import A98N16
import A98N17
import A98N18
import A98N19
import A98N20
import Count98
import Gap98
import Score98

set_option autoImplicit false
open Article169

example : GoldbachBelowTwo.b170 = (349999:ℝ) / 500000 := rfl
example (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N < (GoldbachBelowTwo.D 0.908594081662960139 N:ℝ) :=
  Count98.explicit_count N he hn
example (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu 0.908593691051861088 N :=
  Count98.one_plus_1p908593691051861088 N he hn
example (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.528015768491689756 ∧ Budget64.rowFee N < 1.528015768491689756 ∧
    66.842115437030198542 * H N < Budget64.S N :=
  Rows97.fixed_rows N he hn
example (h : ∀ N : ℕ, Even N → threshold ≤ N → Gap98.deficit N ≤ 0) :
    ∀ N : ℕ, Even N → E 7 14000 ≤ N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  Gap98.article h
#print axioms Article169.A98N01.sumN
#print axioms Article169.A98N01.uniqueLeft
#print axioms Article169.A98N01.sides_card
#print axioms Article169.A98N01.exclusive
#print axioms Article169.A98N01.occupied
#print axioms Article169.A98N01.occupied_far
#print axioms Article169.A98N02.inclusion
#print axioms Article169.A98N02.count
#print axioms Article169.A98N02.price
#print axioms Article169.A98N02.upper
#print axioms Article169.A98N02.slack_pos
#print axioms Article169.A98N02.away
#print axioms Article169.A98N02.gap
#print axioms Article169.A98N02.signed_full
#print axioms Article169.A98N02.improved
#print axioms Article169.A98N02.final_margin
#print axioms Article169.A98N03.joint
#print axioms Article169.A98N04.numeric3
#print axioms Article169.A98N04.numeric4
#print axioms Article169.A98N04.terms
#print axioms Article169.A98N04.mass_step
#print axioms Article169.A98N04.down
#print axioms Article169.A98N04.dual
#print axioms Article169.A98N04.obstruction
#print axioms Article169.A98N05.log_cap
#print axioms Article169.A98N05.obstruction
#print axioms Article169.A98N05.break_even
#print axioms Article169.A98N05.area_lower
#print axioms Article169.A98N05.integrable_s
#print axioms Article169.A98N05.integrable_d
#print axioms Article169.A98N05.shift_loss
#print axioms Article169.A98N05.at_018
#print axioms Article169.A98N06.kept_lower
#print axioms Article169.A98N06.balance_lower
#print axioms Article169.A98N06.total_lower
#print axioms Article169.A98N06.multi_row
#print axioms Article169.A98N06.combined
#print axioms Article169.A98N06.lower
#print axioms Article169.A98N06.signed
#print axioms Article169.A98N06.saved_nn
#print axioms Article169.A98N06.chen
#print axioms Article169.A98N06.d12
#print axioms Article169.A98N07.cancellation
#print axioms Article169.A98N07.loss_pos
#print axioms Article169.A98N07.dominated
#print axioms Article169.A98N07.best_eq
#print axioms Article169.A98N07.margin
#print axioms Article169.A98N07.overlap
#print axioms Article169.A98N08.identity
#print axioms Article169.A98N08.empty_le
#print axioms Article169.A98N08.barrier
#print axioms Article169.A98N08.near_empty
#print axioms Article169.A98N08.split_space
#print axioms Article169.A98N08.adjacent
#print axioms Article169.A98N09.gross_identity
#print axioms Article169.A98N09.gross_floor
#print axioms Article169.A98N09.refund_obstruction
#print axioms Article169.A98N09.price_floor
#print axioms Article169.A98N09.plateau
#print axioms Article169.A98N10.distinct
#print axioms Article169.A98N10.saturation
#print axioms Article169.A98N10.transfer
#print axioms Article169.A98N10.variation_bound
#print axioms Article169.A98N11.triple
#print axioms Article169.A98N11.joint
#print axioms Article169.A98N11.more_le
#print axioms Article169.A98N11.extra_le
#print axioms Article169.A98N11.occupancy
#print axioms Article169.A98N11.count_mixed
#print axioms Article169.A98N12.fee_window
#print axioms Article169.A98N12.joint_gap
#print axioms Article169.A98N12.switch_window
#print axioms Article169.A98N12.far_obstruction
#print axioms Article169.A98N12.direct_identity
#print axioms Article169.A98N12.direct_window
#print axioms Article169.A98N12.direct_strict
#print axioms Article169.A98N12.mass_obstruction
#print axioms Article169.A98N13.data
#print axioms Article169.A98N13.detect
#print axioms Article169.A98N13.count
#print axioms Article169.A98N13.price
#print axioms Article169.A98N13.joint
#print axioms Article169.A98N13.obstruction
#print axioms Article169.A98N13.price_lower
#print axioms Article169.A98N13.split_price
#print axioms Article169.A98N13.subdivide
#print axioms Article169.A98N13.split_barrier
#print axioms Article169.A98N14.pooled
#print axioms Article169.A98N14.margin
#print axioms Article169.A98N15.feasible
#print axioms Article169.A98N15.peak
#print axioms Article169.A98N15.optimal
#print axioms Article169.A98N15.maximum
#print axioms Article169.A98N15.free_row
#print axioms Article169.A98N15.free
#print axioms Article169.A98N15.comparison
#print axioms Article169.A98N16.support_iff
#print axioms Article169.A98N16.outside
#print axioms Article169.A98N16.triple_cells
#print axioms Article169.A98N16.nonanchor_cells
#print axioms Article169.A98N17.enters
#print axioms Article169.A98N17.average
#print axioms Article169.A98N17.collision
#print axioms Article169.A98N17.lower
#print axioms Article169.A98N17.ratio
#print axioms Article169.A98N17.normalizer
#print axioms Article169.A98N18.volume
#print axioms Article169.A98N18.local_model
#print axioms Article169.A98N18.room
#print axioms Article169.A98N18.uniform
#print axioms Article169.A98N18.pooled_model
#print axioms Article169.A98N18.left_sum
#print axioms Article169.A98N18.arc_mono
#print axioms Article169.A98N18.sandwich
#print axioms Article169.A98N18.moment_model
#print axioms Article169.A98N18.direct_moment
#print axioms Article169.A98N18.forced_density
#print axioms Article169.A98N19.joint_return
#print axioms Article169.A98N19.zero_cap
#print axioms Article169.A98N20.raw_bound
#print axioms Article169.A98N20.upper
#print axioms Article169.A98N20.balance_lower
#print axioms Article169.A98N20.split_value
#print axioms Article169.A98N20.narrow
#print axioms Article169.A98N20.joint
#print axioms Article169.A98N20.multi_row
#print axioms Article169.A98N20.combined
#print axioms Article169.Count98.log_cut
#print axioms Article169.Count98.log_pos_cut
#print axioms Article169.Count98.count
#print axioms Article169.Count98.count_pos
#print axioms Article169.Count98.explicit_count
#print axioms Article169.Count98.integer_count
#print axioms Article169.Count98.one_plus_1p908594081662960139
#print axioms Article169.Count98.one_plus_1p908593691051861088
#print axioms Article169.Gap98.combined
#print axioms Article169.Gap98.improves
#print axioms Article169.Gap98.split
#print axioms Article169.Gap98.rest_pos
#print axioms Article169.Gap98.measured
#print axioms Article169.Gap98.near_zero
#print axioms Article169.Gap98.zero_cap
#print axioms Article169.Gap98.positive_of_rest
#print axioms Article169.Gap98.article
#print axioms Article169.Gap98.article_of_rest
#print axioms Article169.Score98.lower
#print axioms Article169.Score98.signed
#print axioms Article169.Score98.saved_nn
#print axioms Article169.Score98.chen
#print axioms Article169.Score98.d12
