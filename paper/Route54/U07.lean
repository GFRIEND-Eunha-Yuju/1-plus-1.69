import Route54.T11
import Route53.Ideal53
import Route53.S12
import Route53.S17

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace Article169.Ux07
open Real Sift GoldbachBelowTwo.Sieve
variable {N : ℕ}

open MeasureTheory intervalIntegral

private theorem constant_lower : 3.5612 ≤ cBuchstab := by
  have hh : (820159 / 100000 : ℚ) ≤ harmonic 2047 := by decide +kernel
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at hh'
  have hg := eulerMascheroniSeq_lt_eulerMascheroniConstant 2047
  rw [eulerMascheroniSeq, show (↑(2047:ℕ) : ℝ) + 1 = 2^11 by norm_num, log_pow,
    Nat.cast_ofNat] at hg
  have h : 0.57696 ≤ eulerMascheroniConstant := by linarith only [hg,hh',log_two_lt_d9]
  have he := (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.57696) 8).trans
    (exp_le_exp.mpr h)
  unfold cBuchstab
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Integrating the reciprocal lower bound for the upper function. -/
private theorem first {s : ℝ} (hs : 2 ≤ s) :
    cBuchstab * log (s - 1) ≤ s * buchstabf cBuchstab s := by
  have hi : IntervalIntegrable (fun t : ℝ => (t - 1)⁻¹) volume 2 s := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun t ht => ?_
    rw [Set.uIcc_of_le hs] at ht
    show t - 1 ≠ 0
    linarith [ht.1]
  have hd : ∀ t ∈ Set.uIcc (2 : ℝ) s, HasDerivAt (fun x : ℝ => log (x - 1)) (t - 1)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    have h : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
    simpa using h.log (by linarith [ht.1])
  have hl : (∫ t in (2 : ℝ)..s, (t - 1)⁻¹) = log (s - 1) := by
    rw [integral_eq_sub_of_hasDerivAt hd hi]
    norm_num
  have hu := buchstabf_integral_eq_from_two cBuchstab hs
  rw [buchstabf_le_two _ le_rfl, mul_zero, sub_zero] at hu
  rw [hu, ← hl, ← intervalIntegral.integral_const_mul]
  refine integral_mono_on hs (hi.const_mul _) (buchstab_intervalIntegrable_shift
    (buchstabF_continuousOn _) (by norm_num) (by linarith)) fun t ht => ?_
  have hp : 0 < t - 1 := by linarith [ht.1]
  rw [← div_eq_mul_inv]
  by_cases h : t - 1 ≤ 3
  · exact (buchstabF_on_zero_three _ hp h).ge
  have hb := (buchstabF_sandwich cBuchstab_pos (le_refl 2) (show 2 ≤ t - 1 by linarith)).1
  rw [buchstabF_on_zero_three _ (by norm_num : (0:ℝ) < 2) (by norm_num)] at hb
  rw [div_le_iff₀ hp, mul_comm]
  refine le_trans ?_ hb
  exact le_trans (by linarith only : cBuchstab ≤ 2 * (cBuchstab / 2))
    (le_add_of_nonneg_right (mul_nonneg (by linarith) (buchstabf_nonneg cBuchstab_pos.le _)))

theorem buchstab_lower : 0.9931 < buchstabf cBuchstab 5.6 := by
  have hl : 1.2685 ≤ log (41/9 - 1) := by
    rw [show (41:ℝ)/9 - 1 = 2^5 / 3^2 by norm_num, log_div (by norm_num) (by norm_num),
      log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    linarith only [log_two_gt_d9, log_three_lt_d9]
  have h₁ := (mul_le_mul constant_lower hl (by norm_num) cBuchstab_pos.le).trans
    (first (by norm_num : (2:ℝ) ≤ 41/9))
  have h₂ : 1 ≤ buchstabF cBuchstab (5.6 - 1) := by
    simpa using External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF
      (by norm_num : (1:ℝ) ≤ 5.6 - 1) 0
  linarith only [h₁,h₂,(buchstabf_sandwich cBuchstab_pos
    (by norm_num : (2:ℝ) ≤ 41/9) (by norm_num : (41:ℝ)/9 ≤ 5.6)).1]

theorem shift_bound : 0.991827 < buchstabf cBuchstab (14/3) := by
  have hl : 1.26851 ≤ log (41/9 - 1) := by
    rw [show (41:ℝ)/9 - 1 = 2^5 / 3^2 by norm_num, log_div (by norm_num) (by norm_num),
      log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    linarith only [log_two_gt_d9, log_three_lt_d9]
  have h₁ := (mul_le_mul constant_lower hl (by norm_num) cBuchstab_pos.le).trans
    (first (by norm_num : (2:ℝ) ≤ 41/9))
  have h₂ : 1 ≤ buchstabF cBuchstab ((14/3) - 1) := by
    simpa using External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF
      (by norm_num : (1:ℝ) ≤ (14/3) - 1) 0
  linarith only [h₁,h₂,(buchstabf_sandwich cBuchstab_pos
    (by norm_num : (2:ℝ) ≤ 41/9) (by norm_num : (41:ℝ)/9 ≤ (14/3))).1]

theorem ordinary_bound : 0.993225 < buchstabf cBuchstab 5.6301 := by
  have hl : 1.26851 ≤ log (41/9 - 1) := by
    rw [show (41:ℝ)/9 - 1 = 2^5 / 3^2 by norm_num, log_div (by norm_num) (by norm_num),
      log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    linarith only [log_two_gt_d9, log_three_lt_d9]
  have h₁ := (mul_le_mul constant_lower hl (by norm_num) cBuchstab_pos.le).trans
    (first (by norm_num : (2:ℝ) ≤ 41/9))
  have h₂ : 1 ≤ buchstabF cBuchstab (5.6301 - 1) := by
    simpa using External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF
      (by norm_num : (1:ℝ) ≤ 5.6301 - 1) 0
  linarith only [h₁,h₂,(buchstabf_sandwich cBuchstab_pos
    (by norm_num : (2:ℝ) ≤ 41/9) (by norm_num : (41:ℝ)/9 ≤ 5.6301)).1]

attribute [local irreducible] Mertens52.eps

theorem factor_strong (hn : threshold ≤ N) :
    0.993 ≤ Kernel53.factor false N ordinary ((N:ℝ)^(0.49:ℝ)) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hl := log_pos hN
  have hs : 5.6 ≤ log (Kernel53.level N ordinary ((N:ℝ)^(0.49:ℝ))) /
      log (Core53.z N ordinary) := by
    rw [Kernel53.level, Core53.z,
      max_eq_right (rpow_le_rpow_of_exponent_le hN.le (by norm_num [ordinary])),
      log_rpow (zero_lt_one.trans hN), log_rpow (zero_lt_one.trans hN)]
    unfold ordinary
    rw [le_div_iff₀ (by positivity)]
    linarith only [hl]
  have h := buchstabf_monotoneOn cBuchstab_pos
    (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 5.6))
    (Set.mem_Ioi.mpr (lt_of_lt_of_le (by norm_num) hs)) hs
  have he : 25000 * Mertens52.eps ≤ 0.0001 := by
    rw [S12.preGen_error]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^4)
      (pow_le_pow_right₀ (by norm_num) (by decide : 4 ≤ 9995))).trans (by norm_num)
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false]
  linarith only [h, he, buchstab_lower]

theorem factor (hn : threshold ≤ N) :
    0.97 ≤ Kernel53.factor false N ordinary ((N:ℝ)^(0.49:ℝ)) :=
  le_trans (by norm_num) (factor_strong hn)

/-- The ordinary root at level exponent 0.49 with the original density estimate. -/
theorem root (hn : threshold ≤ N) (he : Even N) :
    11.9219 * H N ≤ Ideal53.price false N 1 ordinary ((N:ℝ)^(0.49:ℝ)) (N / log N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hl := log_pos hN
  have hh := mul_le_mul (T11.density hn he) (factor_strong hn)
    (by norm_num) (positive_density he ordinary).le
  rw [Ideal53.price, Nat.totient_one, Nat.cast_one, div_one]
  refine le_trans (mul_le_mul_of_nonneg_right (by norm_num : (11.9219:ℝ) ≤ 12.00599*0.993)
    (P13.hpos (above hn)).le) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh
    (by positivity : (0:ℝ) ≤ (N:ℝ) / log N))
  unfold H
  ring

end Article169.Ux07
