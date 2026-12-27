import Witness80

/-! An effective estimate for the entire large-conductor part at a fixed
point x. Choosing the exponent separately at x leaves a seventh power of
log x with a fixed factor in the conductor cutoff. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Large80
open Real Finset LeanLab.PNTPort BV

def bound (x : ℝ) := 10^30 * log x ^ 7
def level (x : ℝ) := ⌊√x / bound x⌋₊

theorem log_uniform {b : ℝ} (h0 : 0 ≤ b) (h8 : b ≤ 8) (x : ℝ) (hx : 2 ≤ x) :
    log x ^ b ≤ 80^8 * x ^ (1/20:ℝ) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  by_cases h : 1 ≤ log x
  · refine (rpow_le_rpow_of_exponent_le h h8).trans ?_
    have ht : 0 < x ^ (1/160:ℝ) := by positivity
    have hm := log_le_sub_one_of_pos (div_pos ht (show (0:ℝ)<2 by norm_num))
    rw [log_div ht.ne' (by norm_num),log_rpow hx0] at hm
    have hl : log x ≤ 80 * x ^ (1/160:ℝ) := by linarith only [hm,log_two_lt_d9]
    have hh := pow_le_pow_left₀ (log_nonneg hx1) hl 8
    rw [mul_pow, ← rpow_mul_natCast hx0.le] at hh
    norm_num at hh ⊢
    exact hh
  exact (rpow_le_one (log_nonneg hx1) (le_of_not_ge h) h0).trans
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_rpow hx1 (by norm_num)))

theorem estimate {x : ℝ} (hx : 2 ≤ x) (hL : 10^30 ≤ log x) :
    ∑ p ∈ (primSigma (level x)).filter (fun p => bound x < p.1),
      ‖psiChi x p.2‖ / p.1.totient ≤ 0.00000005 * x / log x ^ 2 := by
  have hl : 1 < log x := by linarith
  have hp : 0 < log x := by linarith
  let t := logb (log x) (10^30)
  have ht : log x ^ t = 10^30 := Real.rpow_logb hp hl.ne' (by norm_num)
  have ht1 : t ≤ 1 := (rpow_le_rpow_left_iff hl).mp (by rw [ht,rpow_one]; exact hL)
  have ht0 : 0 ≤ t := (rpow_le_rpow_left_iff hl).mp (by rw [ht,rpow_zero]; norm_num)
  let A := t + 2
  have hA : 0 < A := by unfold A; linarith
  have h7 : log x ^ (A + 5) = bound x := by
    rw [show A + 5 = t + 7 by unfold A; ring,rpow_add hp,ht]
    norm_num [bound]
  have h2 : log x ^ A = 10^30 * log x ^ 2 := by
    rw [show A = t + 2 from rfl,rpow_add hp,ht]
    norm_num
  obtain ⟨hk,hi⟩ := Witness80.explicit_typeII
  have hu := main_case hA hk (show (0:ℝ)<80^8 by norm_num) hi
    (log_uniform (by linarith : 0 ≤ A + 5) (by unfold A; linarith)) hx hl.le
  rw [h7,h2] at hu
  refine hu.trans ?_
  rw [div_mul_eq_div_div,div_le_div_iff_of_pos_right (by positivity)]
  apply (div_le_iff₀ (by norm_num)).mpr
  have ht' := Witness80.size
  apply le_trans _ (le_of_eq (show 0.00000005 * 10^30 * x = 0.00000005 * x * 10^30 by ring))
  exact mul_le_mul_of_nonneg_right (by linarith only [ht']) (by linarith)

#print axioms estimate
end Article169.Large80
