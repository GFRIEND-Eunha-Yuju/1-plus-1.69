import Route53.Core53
import PreGen52

/-! The presieve error at E₂(10000) and its cost in Rosser units. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192

namespace Article169.S12
open Core53 Mertens52
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Lower170.Decomp GoldbachBelowTwo.Lower170.Wire

private theorem shift (n m : ℕ) :
    1 / (10 : ℝ) ^ (n + m) * 10 ^ m = 1 / 10 ^ n := by
  rw [pow_add, one_div, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, one_div]

private theorem weaken {m n : ℕ} (h : m ≤ n) :
    1 / (10 : ℝ) ^ n ≤ 1 / 10 ^ m :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- Precision of the all-level Mertens condition at the chosen presieve cutoff. -/
theorem eps_le : eps ≤ 1 / 10 ^ 9999 := by
  unfold eps
  rw [show (10000 : ℕ) = 9999 + 1 from rfl, pow_succ,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

/-- The linear sieve constant cancels exactly five decimal places. -/
theorem preGen_error : 25000 * eps = 1 / 10 ^ 9995 := by
  unfold eps
  rw [← mul_div_assoc, show (25000 : ℝ) * 4 = 10 ^ 5 by norm_num,
    div_eq_mul_one_div, mul_comm, show (10000 : ℕ) = 9995 + 5 from rfl]
  exact shift 9995 5

attribute [local irreducible] Mertens52.eps

theorem preGen_scaled : 25000 * eps * 10 ^ 320 = 1 / 10 ^ 9675 := by
  rw [preGen_error]
  exact shift 9675 320

theorem preGen_scaled_le : 25000 * eps * 10 ^ 320 ≤ 1 / 10 ^ 9000 :=
  preGen_scaled.le.trans (weaken (by decide))

variable {v : ℝ}

private theorem div_bound (hv : 1 / 10 ^ 320 ≤ v) {x : ℝ} (hx : 0 ≤ x) :
    x / v ≤ x * 10 ^ 320 := by
  have h := one_div_le_one_div_of_le (by positivity) hv
  rw [one_div_one_div] at h
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left h hx

/-- Worst-case loss from division by the sifting exponent. -/
theorem preGen_div_le (hv : 1 / 10 ^ 320 ≤ v) :
    25000 * eps / v ≤ 1 / 10 ^ 9675 :=
  (div_bound hv (mul_nonneg (by norm_num) eps_nonneg)).trans preGen_scaled.le

theorem preGen_relative (hv : 1 / 10 ^ 320 ≤ v) :
    25000 * eps ≤ 1 / 10 ^ 9000 * v :=
  (div_le_iff₀ (lt_of_lt_of_le (by positivity) hv)).mp
    ((preGen_div_le hv).trans (weaken (by decide)))

private theorem factor_le : factor ≤ 2 := by
  have hγ : 0 ≤ Real.eulerMascheroniConstant :=
    (show (0 : ℝ) ≤ 1 / 2 by norm_num).trans Real.one_half_lt_eulerMascheroniConstant.le
  exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hγ))

private theorem absorb {n : ℕ} {a b : ℝ}
    (ha : a ≤ 2 * (1 / 10 ^ (n + 1))) (hb : b ≤ 2 * (1 / 10 ^ (n + 1))) :
    a + b ≤ 1 / 10 ^ n := by
  refine (add_le_add ha hb).trans ?_
  rw [← add_mul, ← shift n 1, pow_one, mul_comm (2 + 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

private theorem normalize {x y : ℝ}
    (hx : x / v ≤ y) (hy : 0 ≤ y) : factor / v * x ≤ 2 * y := by
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hx (zero_le_one.trans factor_gt.le)).trans
    (mul_le_mul_of_nonneg_right factor_le hy)

/-- The normalized sieve error leaves room for another additive error of size 10⁻⁹⁰⁰¹. -/
theorem rosser_absorb (hv : 1 / 10 ^ 320 ≤ v) :
    factor / v * (25000 * eps) + 1 / 10 ^ 9001 ≤ 1 / 10 ^ 9000 := by
  apply absorb
  · exact normalize ((preGen_div_le hv).trans (weaken (by decide))) (by positivity)
  · exact le_mul_of_one_le_left (by positivity) (by norm_num)

/-- Both errors can also be charged before multiplication by the Rosser factor. -/
theorem rosser_combined (hv : 1 / 10 ^ 320 ≤ v) :
    factor / v * (25000 * eps + 1 / 10 ^ 9000) ≤ 1 / 10 ^ 8679 := by
  rw [mul_add]
  apply absorb
  · exact normalize ((preGen_div_le hv).trans (weaken (by decide))) (by positivity)
  · exact normalize ((div_bound hv (by positivity)).trans (shift 8680 320).le) (by positivity)

theorem rosser_error_le (hv : 1 / 10 ^ 320 ≤ v) :
    factor / v * (25000 * eps) ≤ 1 / 10 ^ 9000 :=
  (le_add_of_nonneg_right (by positivity)).trans (rosser_absorb hv)

private theorem prod_nonneg (P : Finset ℕ) : 0 ≤ eulerProd gShift P := by
  refine Finset.prod_nonneg fun p _ => sub_nonneg.mpr ?_
  unfold gShift
  by_cases h : 2 ≤ p
  · have h' : (2 : ℝ) ≤ p := by exact_mod_cast h
    rw [div_le_one (by linarith)]
    linarith
  · interval_cases p <;> norm_num

/-- Uniform upper main term with the normalized additive error outside the sieve function. -/
theorem mainPre_upper (hv : 1 / 10 ^ 320 ≤ v) (z D : ℝ) (I P : Finset ℕ) :
    factor / v * mainPreUpperGen eps z D I P ≤
      factor / v * mainPreUpperGen 0 z D I P +
        (I.card : ℝ) * eulerProd gShift P * (1 / 10 ^ 9000) := by
  simp only [mainPreUpperGen, sieveMass_const_one, mul_zero, add_zero, mul_add]
  apply add_le_add le_rfl
  rw [mul_left_comm, mul_left_comm (factor / v), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (rosser_error_le hv)
    (mul_nonneg (Nat.cast_nonneg _) (prod_nonneg P))

/-- The same allowance works with the opposite sign in the lower main term. -/
theorem mainPre_lower (hv : 1 / 10 ^ 320 ≤ v) (z D : ℝ) (I P : Finset ℕ) :
    factor / v * mainPreLowerGen 0 z D I P -
        (I.card : ℝ) * eulerProd gShift P * (1 / 10 ^ 9000) ≤
      factor / v * mainPreLowerGen eps z D I P := by
  simp only [mainPreLowerGen, sieveMass_const_one, mul_zero, sub_zero, mul_sub]
  apply sub_le_sub le_rfl
  rw [mul_left_comm, mul_left_comm (factor / v), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (rosser_error_le hv)
    (mul_nonneg (Nat.cast_nonneg _) (prod_nonneg P))

end Article169.S12
