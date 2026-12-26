import Article169.Credit
import Article169.Five
import Article169.Selberg

/-! Preserve the full main term and the exact net debit. The last four
ranks no longer consume any of the angular allowance. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.Balance
open Tables Sift Joint Angle Pricing Finset

theorem rank_allowance {N : ℕ} {e : ℝ} (hn : threshold ≤ N) (h : Groups N e) :
    (∑ i ∈ Ico 3 8, reduced N (charge N) i) ≤ (P + 5 * (16/25)*e) * H N := by
  have h₁ : ∑ i ∈ Ico 3 8, p i ≤ P := by
    rw [← p_sum]
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans (by decide)))
      (fun i _ _ => by unfold p; positivity)
  have h₂ := sum_le_sum (s:=Ico 3 8) fun i hi =>
    h.1 i (mem_Ico.mp hi).1 ((mem_Ico.mp hi).2.trans (by decide))
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,show (Ico 3 8 : Finset ℕ).card = 5 by decide,
    Nat.cast_ofNat,← mul_assoc] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_right (add_le_add_left h₁ _) (P13.hpos (above hn)).le)

theorem fee_allowance {N : ℕ} {e : ℝ} (hn : threshold ≤ N) (h : Groups N e) :
    Five.fees N ≤ (A + 19 * (16/25)*e) * H N := by
  have h₁ : ∑ i ∈ range 19, a i ≤ A := by
    rw [← a_sum]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by decide)) (fun i _ _ => by
      unfold a markerScale; positivity)
  have h₂ := sum_le_sum (s:=range 19) fun i hi => h.2 i (mem_range.mp hi)
  rw [V19.payment_eq_three,← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_range,Nat.cast_ofNat,← mul_assoc] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_right (add_le_add_left h₁ _) (P13.hpos (above hn)).le)

theorem angular {N : ℕ} {e : ℝ} (hn : threshold ≤ N) (h : Groups N e) :
    Five.total N ≤ (P + A + 384/25*e)*H N := by
  unfold Five.total
  linarith only [rank_allowance hn h,fee_allowance hn h,V17.saving_nonneg N]

theorem lower {N : ℕ} (hn : threshold ≤ N) :
    (Moment.principal N - Moment.deficit N - Five.total N)/18 -
      (OffDiagonal.count N:ℝ) - H N/10^98 < (D b170 N:ℝ) := by
  have h := finite_joint hn (Moment.depth N)
  rw [Moment.depth_eq] at h
  linarith only [h,Five.total_bound hn,P13.hpos (above hn)]

/-- An allowance of either sign is possible in any of the three places.
The auxiliary errors are charged explicitly to the final budget. -/
theorem count {N : ℕ} (hn : threshold ≤ N) {er ea eb : ℝ}
    (hr : Pooled N er) (ha : Five.total N ≤ (P + A + 18*ea)*H N) (hb : Upper N eb)
    (hf : er + ea + eb + 1/10^98 ≤ 1/25000) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  linarith only [(Moment.criterion N er).mp hr,ha,to_upper hn hb,lower hn,
    mul_le_mul_of_nonneg_right hf hp.le,mul_lt_mul_of_pos_right margin.1 hp]

theorem count_groups {N : ℕ} (hn : threshold ≤ N) {er ea eb : ℝ}
    (hr : Pooled N er) (ha : Groups N ea) (hb : Upper N eb)
    (hf : er + 64/75*ea + eb + 1/10^98 ≤ 1/25000) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply count hn hr _ hb hf
  linarith only [angular hn ha]

end Article169.Balance
