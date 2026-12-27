import Close76
import B76N09

/-! A necessary price reduction in the mixed certificate. This is
a restriction on a method of bounding the off-diagonal term.
It gives no lower bound on the number of actual prime pairs. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Barrier76
open Finset Sift Base57 BQ16 Anchor57 Charge55
variable {N p : ℕ}

open Base59
open private Article169.Next75A20.cap_pos from Next75A20

private theorem rank (N i : ℕ) : 0 ≤ R66A11.rankWeight N i := by
  refine sum_nonneg fun p hp ↦ ?_
  have h := mem_filter.mp (R64A06.active_positive hp)
  exact div_nonneg h.2.le (Article169.Next75A20.cap_pos h.1).le

theorem pairs (N : ℕ) :
    0.13074 * ((Side75A15.collisions N).card:ℝ) +
      0.10597 * Next75A15.singlePairs N ≤ 0.23671 * BQ14.sideTriples N := by
  let f (p : ℕ) := (Base60.a N p:ℝ) * ((Base60.b N p).choose 2:ℝ)
  have hs : single N ⊆ V20.survivors N :=
    fun _ hp ↦ (mem_inter.mp (mem_filter.mp hp).1).1
  have h : (∑ p ∈ single N, f p) ≤ BQ14.sideTriples N :=
    sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hh (p : ℕ) (hp : p ∈ single N) : f p = ((Base60.b N p).choose 2:ℝ) := by
    have hi : Base60.a N p = 1 := (mem_filter.mp hp).2
    simp only [f,hi,Nat.cast_one,one_mul]
  have ht : Next75A15.singlePairs N ≤ BQ14.sideTriples N := by
    refine le_trans (sum_le_sum fun p hp ↦ ?_) h
    rw [hh p hp]
    exact Nat.cast_le.mpr (Nat.choose_le_choose 2 (Next75A15.one_le_side (hs hp)))
  have hc : ((Side75A15.collisions N).card:ℝ) ≤ BQ14.sideTriples N := by
    rw [Side75A15.collisions,← sum_boole]
    refine le_trans (sum_le_sum fun p hp ↦ ?_) h
    rw [hh p hp]
    split
    · rename_i he
      exact_mod_cast (show 1 ≤ (Base60.b N p).choose 2 from Nat.choose_pos he)
    · exact Nat.cast_nonneg _
  linarith only [hc,ht]

theorem short_floor (hn : threshold ≤ N) (he : Even N) :
    -(0.033292809238431526 * H N) - 0.78358 * totalErr N ≤ Short76.cost N := by
  have hm : 0 ≤ Base60.missed N :=
    sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold Short76.cost Count75.cost Rank75.credit
  linarith only [pairs N,Rank75.priced hn he,Side75A15.unused_refund N,hm,ht,
    rank N 3,rank N 4,R71A09.side_explicit hn he,P13.hpos (above hn)]

def estimate (N : ℕ) (c : ℝ) : Prop :=
    Short76.cost N + c * H N + (500/89) * due N + (80/89) * (A76N18.long N).card +
      69.49 * totalErr N ≤ 5.1311632573470163 * H N + 3.32 * (H N / Real.log N)

theorem sufficient (hn : threshold ≤ N) (he : Even N) {c : ℝ}
    (hc : (OffDiagonal.count N:ℝ) ≤ c * H N) (h : estimate N c) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have ht := Fusion76.combined hn he
  unfold Short76.combined Clip76.burden at ht
  unfold estimate at h
  linarith only [h,ht,hc]

theorem necessary (hn : threshold ≤ N) (he : Even N) {c : ℝ} (h : estimate N c) :
    c < 5.164456066585448 := by
  have hp := P13.hpos (above hn)
  have hq : H N / Real.log N ≤ H N / 10^20 :=
    div_le_div_of_nonneg_left hp.le (by positivity) (by linarith only [K15.huge hn])
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hd : 0 ≤ due N := sum_nonneg fun _ _ ↦ le_max_right _ _
  apply lt_of_mul_lt_mul_right _ hp.le
  unfold estimate at h
  linarith only [hp,ht,hq,hd,short_floor hn he,h,Nat.cast_nonneg (α := ℝ) (A76N18.long N).card]

theorem required_level (hn : threshold ≤ N) (he : Even N) {k t : ℕ → ℝ}
    (ht : ∀ r ∈ A76N09.main N, 0 < t r)
    (hk : ∀ r ∈ A76N09.main N, 4 ≤ k r * t r)
    (h : estimate N (B76N09.bill N k)) :
    ∃ r ∈ A76N09.main N, 0.5086148803429315 < t r := by
  by_contra! hneg
  have hb := B76N09.budget hn (by norm_num : (0:ℝ) ≤ 4)
    (fun r hr ↦ ⟨ht r hr,hneg r hr⟩) hk
  linarith only [hb,necessary hn he h]

theorem half_excluded (hn : threshold ≤ N) (he : Even N) {k t : ℕ → ℝ}
    (ht : ∀ r ∈ A76N09.main N, 0 < t r ∧ t r ≤ 0.5)
    (hk : ∀ r ∈ A76N09.main N, 4 ≤ k r * t r) :
    ¬ estimate N (B76N09.bill N k) := by
  intro h
  linarith only [B76N09.half_level hn ht hk,necessary hn he h]

#print axioms required_level
#print axioms half_excluded
end Article169.Barrier76
