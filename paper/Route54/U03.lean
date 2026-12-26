import Route54.T01
import Route53.S12

/-! A uniform lower bound for the shifted root at exponent 0.49. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Article169.Ux03
open Real Sift GoldbachBelowTwo.Sieve

attribute [local irreducible] Mertens52.eps

/-- The lower Euler sequence at 63 uses only the logarithm of two. -/
private theorem gamma_lower : 0.569 < eulerMascheroniConstant := by
  have hh : (4.7282 : ℝ) ≤ (harmonic 63 : ℝ) := by norm_num
  apply lt_trans _ (eulerMascheroniSeq_lt_eulerMascheroniConstant 63)
  rw [eulerMascheroniSeq, show ((63 : ℕ) : ℝ) + 1 = 2 ^ 6 by norm_num, log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hh, log_two_lt_d9]

/-- At four the closed form is exp(γ) log(3) / 2. -/
theorem four_lower : 0.97001 < buchstabf cBuchstab 4 := by
  have he : 1.766 ≤ exp eulerMascheroniConstant := by
    refine le_trans ?_ (exp_le_exp.mpr gamma_lower.le)
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [buchstabf_eq_on_2_4 _ (by norm_num) le_rfl, cBuchstab,
    show (4 : ℝ) - 1 = 3 by norm_num]
  have hp := mul_le_mul he log_three_gt_d9.le (by norm_num) (exp_pos _).le
  linarith only [hp]

variable {N : ℕ}

/-- The shifted sifting parameter is at least four throughout the range. -/
theorem parameter (hn : threshold ≤ N) :
    4 ≤ log (Kernel53.level N shifted ((N : ℝ) ^ (0.49 : ℝ))) /
      log (Core53.z N shifted) := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hz : 0 < log (Core53.z N shifted) := by
    rw [Core53.z, log_rpow hp]
    exact mul_pos (by norm_num [shifted]) (log_pos hN)
  rw [le_div_iff₀ hz]
  refine le_trans ?_ (log_le_log (rpow_pos_of_pos hp (0.49 : ℝ)) (le_max_right _ _))
  rw [Core53.z, log_rpow hp, log_rpow hp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num [shifted]) (log_pos hN).le

/-- Monotonicity from four leaves room for the full presieve correction. -/
theorem factor_strong (hn : threshold ≤ N) :
    0.97 < Kernel53.factor false N shifted ((N : ℝ) ^ (0.49 : ℝ)) := by
  have hs := parameter hn
  have hf := four_lower.trans_le (buchstabf_monotoneOn cBuchstab_pos
    (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (lt_of_lt_of_le (by norm_num) hs)) hs)
  have he : 25000 * Mertens52.eps ≤ 0.00001 := by
    rw [S12.preGen_error]
    exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10 ^ 5)
      (pow_le_pow_right₀ (by norm_num) (by decide : 5 ≤ 9995))).trans (by norm_num)
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false]
  linarith only [hf, he]

theorem factor (hn : threshold ≤ N) :
    0.82 ≤ Kernel53.factor false N shifted ((N : ℝ) ^ (0.49 : ℝ)) :=
  le_trans (by norm_num) (factor_strong hn).le

end Article169.Ux03
