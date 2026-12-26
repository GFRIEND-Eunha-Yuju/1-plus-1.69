import Route54.T01
import Route53.S12
import Route53.S10

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000
namespace Article169.Ux10
open Real Sift GoldbachBelowTwo.Sieve
variable {N : ℕ}

/-- The 99th lower approximation uses the exact endpoint log 100. -/
theorem gamma_lower : 0.572 ≤ eulerMascheroniConstant := by
  have hh : (51773:ℚ) / 10000 ≤ harmonic 99 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at hh'
  refine le_trans ?_ (eulerMascheroniSeq_lt_eulerMascheroniConstant 99).le
  change _ ≤ (harmonic 99 : ℝ) - log ((99 : ℕ) + 1 : ℝ)
  rw [show ((99 : ℕ) + 1 : ℝ) = 10^2 by norm_num, log_pow, Nat.cast_ofNat, log_ten_eq]
  linarith only [hh', log_two_lt_d9, log_five_lt_d9]

/-- The exact value at four gives a uniform lower bound for every larger argument. -/
theorem buchstabf_lower {s : ℝ} (hs : 4 ≤ s) : 0.972 ≤ buchstabf cBuchstab s := by
  have hexp : 1.77 ≤ exp eulerMascheroniConstant := by
    refine le_trans ?_ ((sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.572) 6).trans
      (exp_le_exp.mpr gamma_lower))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  refine le_trans ?_ (buchstabf_monotoneOn_zero cBuchstab_pos
    (Set.mem_Ici.mpr (by norm_num : (0:ℝ) ≤ 4)) (Set.mem_Ici.mpr (by linarith only [hs])) hs)
  rw [buchstabf_eq_on_2_4 _ (by norm_num : (2:ℝ) ≤ 4) le_rfl,
    show (4:ℝ) - 1 = 3 by norm_num, cBuchstab]
  have h := mul_le_mul hexp log_three_gt_d9.le (by norm_num) (exp_pos _).le
  linarith only [h]

attribute [local irreducible] Mertens52.eps

/-- The shifted sieve at exponent 0.49 reaches four with room for the pre-sieve error. -/
theorem f4 (hn : threshold ≤ N) :
    0.97 ≤ Kernel53.factor false N shifted ((N:ℝ)^(0.49:ℝ)) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hz := (S10.z_gt_one_iff hn).mpr (show 0 < shifted by norm_num [shifted])
  have hs : 4 ≤ log (Kernel53.level N shifted ((N:ℝ)^(0.49:ℝ))) /
      log (Core53.z N shifted) := by
    rw [le_div_iff₀ (log_pos hz)]
    refine le_trans ?_ (log_le_log (rpow_pos_of_pos hp (0.49:ℝ)) (le_max_right _ _))
    rw [Core53.z, log_rpow hp, log_rpow hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num [shifted]) (log_pos hN).le
  have he : 25000 * Mertens52.eps ≤ 0.001 := by
    rw [S12.preGen_error]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^3)
      (pow_le_pow_right₀ (by norm_num) (by decide : 3 ≤ 9995))).trans (by norm_num)
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false]
  linarith only [buchstabf_lower hs, he]

end Article169.Ux10
