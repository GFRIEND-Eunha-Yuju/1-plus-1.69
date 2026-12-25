import EKLimit051

/-! # The symmetric interval factor in the EK transform

The integration variable is real, but the frequency may be any complex number.
The set integral uses `Ioc (-b) b`, not an oriented interval with reversed endpoints.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open MeasureTheory Set
namespace GoldbachBelowTwo.Hydra051.EKLimit

/-- No strip restriction is needed for continuity on the real line. -/
theorem continuous_interval_exp (t : ℂ) :
    Continuous (fun v : ℝ ↦ Complex.exp (-(2 * Complex.I * t) * v)) := by
  fun_prop

/-- In particular the integral on `(-b,b]` is an actual Bochner integral. -/
theorem integrableOn_interval_exp (b : ℝ) (t : ℂ) :
    IntegrableOn (fun v : ℝ ↦ Complex.exp (-(2 * Complex.I * t) * v)) (Ioc (-b) b) :=
  ((continuous_interval_exp t).intervalIntegrable (-b) b).1

/-- Exact symmetric interval factor at a nonzero complex frequency. -/
theorem integral_interval_exp {b : ℝ} {t : ℂ} (hb : 0 < b) (ht : t ≠ 0) :
    (∫ v : ℝ in Ioc (-b) b, Complex.exp (-(2 * Complex.I * t) * v)) =
      2 * Complex.sin (2 * t * b) / (2 * t) := by
  have hc : -(2 * Complex.I * t) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ht)
  rw [← intervalIntegral.integral_of_le (show -b ≤ b by linarith),
    integral_exp_mul_complex hc, Complex.ofReal_neg,
    show -(2 * Complex.I * t) * (b : ℂ) = -(2 * t * b) * Complex.I by ring,
    show -(2 * Complex.I * t) * -(b : ℂ) = (2 * t * b) * Complex.I by ring,
    show -(2 * Complex.I * t) = -Complex.I * (2 * t) by ring,
    ← div_div, div_neg, Complex.div_I, Complex.sin]
  ring

/-- The same factor in EK normalization, with its central value `2b` filled in. -/
theorem integral_interval_exp_S {b : ℝ} (hb : 0 < b) (t : ℂ) :
    (∫ v : ℝ in Ioc (-b) b, Complex.exp (-(2 * Complex.I * t) * v)) =
      2 * EKLaplace.S t b := by
  by_cases ht : t = 0
  · subst t
    rw [← intervalIntegral.integral_of_le (show -b ≤ b by linarith)]
    simp [intervalIntegral.integral_const, Complex.real_smul]
    ring
  · rw [integral_interval_exp hb ht, EKLaplace.S, ite_eq_right ht, mul_div_assoc]

end GoldbachBelowTwo.Hydra051.EKLimit
