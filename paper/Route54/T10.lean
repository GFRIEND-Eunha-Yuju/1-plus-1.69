import Route53.Ideal53
import Route53.S10
import Route53.S12
import Route52.L08
import Route52.J11a
import Article169.K03
import Article169.U09

set_option autoImplicit false
set_option maxRecDepth 8192
namespace Article169.T10
open Real Sift GoldbachBelowTwo.Sieve
variable {N : ℕ} {c D s : ℝ}

theorem density_log (hn : threshold ≤ N) (he : Even N) (hc : ordinary ≤ c) :
    Q11.density (small N c) * log N ≤ 35.36 * CN N := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hL := log_pos hN
  have hm := log_le_log (rpow_pos_of_pos hp ordinary) (Nat.le_ceil _)
  rw [log_rpow hp] at hm
  have hcn := lt_trans (by norm_num : (0:ℝ) < 65/100) (Sector.cn N)
  have ha := L08.G_lower he (le_refl (Cut.low N - 1))
  have hb := J11a.mass_density_le hn he (Cut.low N - 1)
  have h : (65/100/2 : ℝ) * (ordinary * log N) * Q11.density (small N ordinary) ≤ CN N := by
    refine le_trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul (div_le_div_of_nonneg_right P13.c2.le (by norm_num)) hm
        (mul_nonneg (by norm_num [ordinary]) hL.le) (by linarith only [P13.c2])).trans ha)
      (positive_density he ordinary).le) ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right hcn.le hb
  refine (mul_le_mul_of_nonneg_right (U09.density_antitone N hc) hL.le).trans ?_
  change Q11.density (small N ordinary) * log N ≤ 35.36 * CN N
  unfold ordinary at h ⊢
  linarith only [h, hcn]

theorem buchstab_bounds (hs : 1 ≤ s) :
    0 ≤ buchstabf cBuchstab s ∧ buchstabf cBuchstab s ≤ buchstabF cBuchstab s ∧
    buchstabF cBuchstab s ≤ 3.899 := by
  refine ⟨buchstabf_nonneg cBuchstab_pos.le _,
    (buchstabf_lt_buchstabF cBuchstab_pos (zero_lt_one.trans_le hs)).le, ?_⟩
  refine (buchstabF_antitoneOn_one cBuchstab_pos (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hs) hs).trans ?_
  rw [buchstabF_on_zero_two _ zero_lt_one (by norm_num), div_one, cBuchstab]
  have hh := (exp_le_exp.mpr eulerMascheroniConstant_lt_two_thirds.le).trans
    (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 6))
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

attribute [local irreducible] Mertens52.eps

theorem factor_abs (hn : threshold ≤ N) (hc : 0 < c) (up : Bool) (D : ℝ) :
    |Kernel53.factor up N c D| ≤ 3.9 := by
  have hz := (S10.z_gt_one_iff hn).mpr hc
  have hs : 1 ≤ log (Kernel53.level N c D) / log (Core53.z N c) :=
    (one_le_div (log_pos hz)).mpr (log_le_log (zero_lt_one.trans hz) (le_max_left _ _))
  obtain ⟨hf, hfF, hF⟩ := buchstab_bounds hs
  have he : 25000 * Mertens52.eps ≤ 0.001 := by
    rw [S12.preGen_error]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^3)
      (pow_le_pow_right₀ (by norm_num) (by decide : 3 ≤ 9995))).trans (by norm_num)
  cases up <;> simp only [Kernel53.factor, Bool.false_eq_true, ite_false, ite_true, abs_le] <;>
    constructor <;> linarith only [hf, hfF, hF, he, Mertens52.eps_nonneg]

private theorem sqrt_log {t j : ℕ} (ht : 5 ≤ t) (hj : j*2 ≤ 10^5)
    (hn : E 7 t ≤ N) : (10:ℝ)^j ≤ √(log N) := by
  have h : 10^(j*2) ≤ E 6 t := by
    refine le_trans ?_ ((P20.steps t (by omega)).monotone (by decide : 2 ≤ 6))
    rw [E_step 1, E_one]
    exact Nat.pow_le_pow_right (by decide) (le_trans hj
      (Nat.pow_le_pow_right (by decide) ht))
  rw [E_step 6] at hn
  generalize E 6 t = k at h hn
  have hl := log_le_log (show (0:ℝ) < ((10^k : ℕ) : ℝ) by positivity)
    (show ((10^k : ℕ) : ℝ) ≤ N by exact_mod_cast hn)
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at hl
  have ht : 1 ≤ log 10 := (le_log_iff_exp_le (by norm_num)).mpr
    (exp_one_lt_three.le.trans (by norm_num))
  apply le_sqrt_of_sq_le
  rw [← pow_mul]
  exact (show (10:ℝ)^(j*2) ≤ k by exact_mod_cast h).trans
    ((le_mul_of_one_le_right (Nat.cast_nonneg k) ht).trans hl)

theorem density_le (hn : threshold ≤ N) (he : Even N) (hc : ordinary ≤ c) :
    Q11.density (small N c) ≤ 1 / 10^10001 := by
  have hL := log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hs := sqrt_pos_of_pos hL
  apply le_of_mul_le_mul_right _ hL
  refine (density_log hn he hc).trans ((mul_le_mul_of_nonneg_left (K03.cn_sqrt hn)
    (by norm_num : (0:ℝ) ≤ 35.36)).trans ?_)
  rw [← mul_assoc]
  conv_rhs => rw [← mul_self_sqrt hL.le, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hs.le
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (sqrt_log (by decide : 5 ≤ 14000) (by decide : 10005*2 ≤ 10^5) hn)
  rw [show (10005:ℕ) = 4 + 10001 by decide, pow_add]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem coefficient_abs (hn : threshold ≤ N) (he : Even N) (hc : ordinary ≤ c)
    {x : ℝ} (hx : |x| ≤ 3.9) : |Q11.density (small N c) * x| ≤ 1 / 10^10000 := by
  rw [abs_mul, abs_of_pos (positive_density he c)]
  refine (mul_le_mul (density_le hn he hc) hx (abs_nonneg _) (by positivity)).trans ?_
  rw [show (10001:ℕ) = 10000 + 1 by decide, pow_succ, ← div_div, div_mul_eq_mul_div]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 10)).mpr
    (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))

theorem density_buchstab (hn : threshold ≤ N) (he : Even N) (hc : ordinary ≤ c)
    (hs : 1 ≤ s) :
    |Q11.density (small N c) * buchstabF cBuchstab s| ≤ 1 / 10^10000 ∧
    |Q11.density (small N c) * buchstabf cBuchstab s| ≤ 1 / 10^10000 := by
  obtain ⟨hf, hfF, hF⟩ := buchstab_bounds hs
  have hu := hF.trans (by norm_num : (3.899:ℝ) ≤ 3.9)
  exact ⟨coefficient_abs hn he hc ((abs_of_nonneg (hf.trans hfF)).le.trans hu),
    coefficient_abs hn he hc ((abs_of_nonneg hf).le.trans (hfF.trans hu))⟩

theorem density_factor (hn : threshold ≤ N) (he : Even N) (hc : ordinary ≤ c)
    (up : Bool) (D : ℝ) :
    |Q11.density (small N c) * Kernel53.factor up N c D| ≤ 1 / 10^10000 :=
  coefficient_abs hn he hc (factor_abs hn (lt_of_lt_of_le (by norm_num [ordinary]) hc) up D)

theorem price_abs (hn : threshold ≤ N) (he : Even N) (hc : ordinary ≤ c)
    (up : Bool) (d : ℕ) (D X : ℝ) :
    |Ideal53.price up N d c D X| ≤ |X / d.totient| / 10^10000 := by
  rw [Ideal53.price, abs_mul, div_eq_mul_one_div (|X / d.totient|)]
  exact mul_le_mul_of_nonneg_left (density_factor hn he hc up D) (abs_nonneg _)

end Article169.T10
