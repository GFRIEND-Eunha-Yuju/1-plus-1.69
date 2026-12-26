import Article169.H01
import Article169.H02
import Article169.H03
import Article169.H04
import Article169.H05
import Article169.H06
import Article169.H07
import Article169.H08
import Article169.H09
import Article169.Model

/-! A finite comparison. The signed progression error is retained until
the last lemma, which states its distribution hypothesis explicitly. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
open scoped Classical
namespace Article169.Progression51
open Finset Real Weighted F20
variable {N d : ℕ} {w : Finset ℕ → ℝ}

theorem coefficients (hw : ∀ s ∈ Y15.family (Cut.low N) d, |w s| ≤ 1) :
    ∀ q ∈ interval N d, |coeff N d w q| ≤ 36 * tau q ^ 3 :=
  fun _ hq => H03.coeff_le (mem_Icc.mp hq).1 hw

theorem identity (N d : ℕ) (w : Finset ℕ → ℝ) :
    model N d w + psiErr N d w - total N d w =
      ∑ q ∈ coprime N d, coeff N d w q * (psiAP (x N) q N - logAP N q) := by
  have h : (∑ q ∈ coprime N d, coeff N d w q * logAP N q) = total N d w := by
    rw [H01.grouped]
    refine sum_subset (filter_subset _ _) ?_
    intro q hq he
    have hnc : ¬ q.Coprime N := fun h => he (mem_filter.mpr ⟨hq,h⟩)
    rw [H02.logAP_eq_zero hnc,mul_zero]
  rw [← h, model, psiErr, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem precision (hn : threshold ≤ N) (hd : (d:ℝ) ≤ (N:ℝ)^(0.102:ℝ))
    (hw : ∀ s ∈ Y15.family (Cut.low N) d, |w s| ≤ 1) :
    |model N d w + psiErr N d w - total N d w| ≤ 2 * H N / 10^150 := by
  have hc := coefficients hw
  rw [identity]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ coprime N d, (|coeff N d w q| * |psiAP (x N) q N - thetaAP (x N) q N| +
        |coeff N d w q| * log N) := by
      refine sum_le_sum fun q _ => ?_
      rw [abs_mul, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have ht := H02.thetaAP_sub_logAP (above hn) q
      refine (abs_sub_le _ (thetaAP (x N) q N) _).trans (add_le_add le_rfl ?_)
      rw [abs_of_nonneg ht.1]; exact ht.2
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul]
      linarith only [H04.weighted_powers_le_strong hn hd hc, H05.coeff_mass_log_150 hn hd hc]

def corrected (N d : ℕ) (w : Finset ℕ → ℝ) :=
  model N d w + (∑ p ∈ Sift.pool N, log p * G09.gap N p) -
    18 * ∑ p ∈ Cut.dead N, log p

theorem lower (hn : threshold ≤ N) (hd : (d:ℝ) ≤ (N:ℝ)^(0.102:ℝ))
    (hd' : 1 ≤ d) (hw' : w ∅ = 1)
    (hw : ∀ s ∈ Y15.family (Cut.low N) d, |w s| ≤ 1) :
    corrected N d w + psiErr N d w - 2 * H N / 10^150 ≤ log N * Band.raw N := by
  unfold corrected
  linarith only [(abs_le.mp (precision hn hd hw)).2, H06.total_gap_dead hn hd' hw']

theorem balance (hn : threshold ≤ N) (hd : (d:ℝ) ≤ (N:ℝ)^(0.102:ℝ))
    (hd' : 1 ≤ d) (hw' : w ∅ = 1)
    (hw : ∀ s ∈ Y15.family (Cut.low N) d, |w s| ≤ 1) :
    corrected N d w + psiErr N d w - 2 * H N / 10^150 -
      log N * (Thin.cost N + 36 * H N / 10^150) ≤
        log N * (Thin.main N - Thin.cost N) := by
  have hl : 0 ≤ log N := by linarith only [K15.huge hn]
  linarith only [lower hn hd hd' hw' hw, mul_le_mul_of_nonneg_left (Model.precision hn).2 hl]

def BVSlice (N d : ℕ) : Prop :=
  (∑ q ∈ coprime N d, H07.error N q) ≤ (N:ℝ) / (1 + log N)^135

theorem of_bv (hn : threshold ≤ N) (hd : (d:ℝ) ≤ (N:ℝ)^(0.102:ℝ))
    (hw : ∀ s ∈ Y15.family (Cut.low N) d, |w s| ≤ 1)
    (hb : BVSlice N d) : |psiErr N d w| ≤ H N / 10^150 := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hu := H09.weighted_bv hn hd (coefficients hw) (fun q hq =>
    H08.psiAP_error_le (above hn) (mem_Icc.mp (mem_filter.mp hq).1).1
      ((mem_Icc.mp (mem_filter.mp hq).1).2.trans (by
        have h := G12.level_bound (Nat.zero_lt_one.trans (above hn)) hd
        exact_mod_cast h.trans (Real.rpow_le_self_of_one_le
          (by exact_mod_cast (show 1 ≤ N from Nat.le_of_lt (above hn))) (by norm_num)))))
    (k:=3) (C:=1) (by norm_num) (by rw [one_mul]; exact hb)
  refine hu.trans ?_
  have hr : √(3888 * (1:ℝ)) ≤ 63 := by
    rw [Real.sqrt_le_iff]; norm_num
  have ht : √(3888 * (1:ℝ)) * 10^150 ≤ CN N * log N := by
    have ht := mul_le_mul_of_nonneg_right (Sector.cn N).le hl.le
    linarith only [ht,hr,K15.huge hn]
  have hh := mul_le_mul_of_nonneg_right ht (sq_nonneg (log N))
  have hcn : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hhh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le
    (show log N ≤ 1 + log N by linarith) 3) hcn
  rw [mul_one] at hh
  unfold H
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg N : (0:ℝ) ≤ N),
    mul_le_mul_of_nonneg_right hhh (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

end Article169.Progression51
