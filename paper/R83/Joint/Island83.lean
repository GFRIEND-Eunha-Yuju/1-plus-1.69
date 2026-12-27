import Close82
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000
open scoped Classical

namespace Article169.Island83
open Finset Sift Charge55 B81N14
open private Article169.B81N14.mixed_price from B81N14
open private Article169.A77N16.exact0
  Article169.A77N16.shared_nn from A77N16

theorem draw_four (N : ℕ) :
    B81N14.draw N ≤ Quartic70.fourth N := by
  have h (k : ℕ) : (k-1).choose 3 ≤ k.choose 4 := by
    cases k with
    | zero => decide
    | succ k => simp [Nat.choose]
  have hs : B81N14.rows N ⊆ V20.survivors N :=
    fun _ hp ↦ (mem_inter.mp (mem_sdiff.mp hp).1).1
  unfold B81N14.draw Quartic70.fourth
  exact le_trans
    (sum_le_sum (s := B81N14.rows N) fun p _ ↦
      Nat.cast_le.mpr (h (Anchor57.start N p).card))
    (sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ ↦ Nat.cast_nonneg _))

set_option maxHeartbeats 5000000 in
theorem island_short {N : ℕ}
    (hn : threshold ≤ N) (he : Even N) :
    0.083846192291857 * H N +
    0.634271780913277 * (H N / Real.log N) -
    4.00000000000004 * totalErr N -
    A81N14.residual N + A81N14.returned N +
    carry N + A78N03.credit N 0.222 +
    A79N08.choice N + A81N14.shortfall N +
    excess true N + free N + singles N <
    (D b170 N : ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr
    (Band59.lower_count hn
      (show Band59.index ≤ b170 by
        norm_num [Band59.index,b170])))
  have ha := B81N14.aggregate true hn
  norm_num [third,side,fourth] at ha
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  linarith only [B81N14.before hn he,ha,draw_four N,
    Article169.B81N14.mixed_price hn he,
    Article169.A77N16.exact0 hn he,
    Article169.A77N16.shared_nn N,
    A79N16.lower_error hn he,A79N16.fourth hn he,
    A79N16.split_error N,A79N16.fee_nn N 1,
    A79N16.fee_nn N 2,A79N16.fee_nn N 3,
    A81N14.signed_eq N,hp,hh]

end Article169.Island83
