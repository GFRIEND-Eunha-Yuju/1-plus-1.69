import EKLimit051

/-! # A symmetric window of translates of the reciprocal hyperbolic kernel -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open MeasureTheory Set
namespace GoldbachBelowTwo.Hydra051.EKLimit

/-- At `v = ±b` the two primitive values have the same denominator. -/
private theorem shift_primitive_add (y v : ℝ) :
    Real.sinh (y + v) / (1 + Real.cosh (y + v)) =
      (Real.sinh y + Real.sinh v) / (Real.cosh y + Real.cosh v) := by
  rw [div_eq_div_iff (add_pos zero_lt_one (Real.cosh_pos _)).ne'
    (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne', Real.sinh_add, Real.cosh_add]
  linear_combination Real.sinh y * Real.cosh_sq_sub_sinh_sq v +
    Real.sinh v * Real.cosh_sq_sub_sinh_sq y

/-- Integrate the shifted kernel on the half-open symmetric window, for every real shift. -/
theorem integral_cosh_shift {b : ℝ} (hb : 0 < b) (y : ℝ) :
    (∫ v in Set.Ioc (-b) b, (1 + Real.cosh (y + v))⁻¹) =
      2 * Real.sinh b / (Real.cosh y + Real.cosh b) := by
  let F (v : ℝ) := Real.sinh (y + v) / (1 + Real.cosh (y + v))
  have hn (v : ℝ) : 1 + Real.cosh (y + v) ≠ 0 := (add_pos zero_lt_one (Real.cosh_pos _)).ne'
  have hd (v : ℝ) : HasDerivAt F (1 + Real.cosh (y + v))⁻¹ v := by
    have h := (hasDerivAt_id' v).const_add y
    convert h.sinh.fun_div (h.cosh.const_add 1) (hn v) using 1
    field_simp [hn v]
    nlinarith [Real.cosh_sq_sub_sinh_sq (y + v)]
  have hc : Continuous (fun v : ℝ ↦ (1 + Real.cosh (y + v))⁻¹) :=
    (continuous_const.add (Real.continuous_cosh.comp (continuous_const.add continuous_id'))).inv₀ hn
  rw [← intervalIntegral.integral_of_le (show -b ≤ b by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hd v) (hc.intervalIntegrable _ _)]
  simp only [F, shift_primitive_add, Real.sinh_neg, Real.cosh_neg, ← sub_div]
  ring

/-- Complex inversion after coercion of the real denominator, as in `raw_integral_eq`. -/
theorem integral_cosh_shift_complex {b : ℝ} (hb : 0 < b) (y : ℝ) :
    (∫ v in Set.Ioc (-b) b, ((1 + Real.cosh (y + v) : ℝ) : ℂ)⁻¹) =
      2 * (Real.sinh b : ℂ) / ((Real.cosh y + Real.cosh b : ℝ) : ℂ) := by
  simp only [← Complex.ofReal_inv, integral_complex_ofReal, integral_cosh_shift hb y,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]

end GoldbachBelowTwo.Hydra051.EKLimit
