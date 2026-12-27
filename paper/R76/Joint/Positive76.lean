import Refund76
import R70A14

/-! A lower bound on the positive part, retaining the finite error. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Clip76
open Finset Sift Base57 BQ16 Anchor57 Charge55
variable {N p : ℕ}

open Filter
open private Article169.BG09.sum_cap from Route57.G09

theorem explicit_refund (hn : threshold ≤ N) (he : Even N) :
    0.188765191452045464 * H N + 0.06565081548605266 * (H N / Real.log N) -
      6.72990625 * totalErr N < refund N := by
  have hp := P13.hpos (above hn)
  have ha := R70A14.anchors hn he
  unfold BE11.base at ha
  have h3 := Pair74.lower hn he (by decide : 3 ≤ 3) (by decide)
  have h4 := Pair74.lower hn he (by decide : 3 ≤ 4) (by decide)
  have h5 := Pair74.lower hn he (by decide : 3 ≤ 5) (by decide)
  have h6 := Pair74.lower hn he (by decide : 3 ≤ 6) (by decide)
  have h7 := Pair74.lower hn he (by decide : 3 ≤ 7) (by decide)
  norm_num [Pair74.rate,List.getD] at h3 h4 h5 h6 h7
  linarith only [hp,div_nonneg hp.le (Real.log_natCast_nonneg N), moments hn,
    ha,R71A08.base_tight hn he,h3,h4,h5,h6,h7,
    R71A08.anchor_full_tight hn he,R66A08.pair01 hn he,R66A08.pair02 hn he,
    Rect64.pair11 hn he,Rect64.pair12 hn he,Rect64.pair22 hn he,
    R71A11.explicit_all_refined hn he,R71A09.side_explicit hn he,R71A10.explicit_sharp hn he,
    R70A16.tri01 hn he,R70A16.tri10 hn he,R70A16.cube1 hn he,
    R70A16.tri20 hn he,R70A16.tri21 hn he]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.269194294345311652 * H N + 0.26919429434504 * (H N / Real.log N) +
      0.178 * R70A12.markedErr N - 3.17800000000000178 * totalErr N <
      Base57.total N := by
  rw [BG01.transpose hn,← J11a.rough_eq hn]
  change _ < 0.178 * Book52.sift N ordinary - Base57.marked N
  have hp := P13.hpos (above hn)
  linarith only [hp,div_nonneg hp.le (Real.log_natCast_nonneg N),R71A08.base_tight hn he,
    R70A12.root_complement hn he,BG10.marked_upper hn he]

theorem clean_sum (hn : threshold ≤ N) :
    Base57.total N + refund N ≤
      (∑ p ∈ candidates N, score N p) + 0.178 * (2 * (H N / 10^150)) := by
  have sub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have cut : (∑ p ∈ V20.survivors N \ Base57.clean N, max (score N p) 0) ≤
      0.178 * (2 * (H N / 10^150)) := by
    refine le_trans (sum_le_sum fun p _ ↦ max_le (BG09.score_le N p) (by norm_num)) ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (BN09.exceptional_card hn) (by norm_num)
  rw [sum_sdiff_eq_sub sub] at cut
  have h : (∑ p ∈ Base57.clean N, max (score N p) 0) = ∑ p ∈ candidates N, score N p := by
    rw [candidates,sum_filter]
    refine sum_congr rfl fun p hp ↦ ?_
    by_cases h : 0 < score N p
    · have hl : (N-p).primeFactorsList.length ≤ 3 := by
        by_contra he
        exact (BG09.four_neg hp (by omega)).not_ge h.le
      rw [ite_eq_left ⟨hl,h⟩,max_eq_left h.le]
    · rw [ite_eq_right (fun e ↦ h e.2),max_eq_right (le_of_not_gt h)]
  have eq : Base57.total N + refund N = ∑ p ∈ V20.survivors N, max (score N p) 0 := by
    rw [Base57.total,refund,← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rcases le_total (score N p) 0 with h|h
    · rw [max_eq_right h,max_eq_right (neg_nonneg.mpr h),add_neg_cancel]
    · rw [max_eq_left h,max_eq_left (neg_nonpos.mpr h),add_zero]
  linarith only [h,eq,cut]

def mass (N : ℕ) : ℝ := (∑ p ∈ candidates N, score N p) / 0.178

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2.57280609998515233 * H N + 1.881 * (H N / Real.log N) + R70A12.markedErr N -
      55.663 * totalErr N < mass N := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold mass
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 0.178)]
  linarith only [clean_sum hn,explicit_refund hn he,signed hn he,hp,ht,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem cap_mass (N : ℕ) : mass N ≤ ((candidates N).card:ℝ) := by
  unfold mass
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.178)]
  linarith only [Article169.BG09.sum_cap N (candidates N)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    2.5728060999851523 * H N < mass N ∧
    2.5728060999851523 * H N < ((candidates N).card:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  suffices h : 2.5728060999851523 * H N < mass N from ⟨h,h.trans_le (cap_mass N)⟩
  linarith only [hp,div_nonneg hp.le (Real.log_natCast_nonneg N),hm,lower hn he,Band55.small_error hn hb]

#print axioms lower
#print axioms eventual
end Article169.Clip76
