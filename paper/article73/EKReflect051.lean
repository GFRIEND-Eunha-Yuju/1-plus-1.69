import EKLimit051

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open MeasureTheory Set
namespace GoldbachBelowTwo.Hydra051.EKLimit

/-- Reflect the negative half-line to obtain twice the integral in `raw_integral_eq`.
Only the integrability of the full exponential kernel is required. -/
theorem integral_exp_eq_two_mul_cosh (b : ℝ) (t : ℂ)
    (hf : Integrable (fun y : ℝ ↦ Complex.exp (2 * Complex.I * t * y) /
      ((Real.cosh y + Real.cosh b : ℝ) : ℂ))) :
    (∫ y : ℝ, Complex.exp (2 * Complex.I * t * y) /
      ((Real.cosh y + Real.cosh b : ℝ) : ℂ)) =
      2 * ∫ y in Ioi (0 : ℝ), Complex.cosh (2 * Complex.I * t * y) /
        ((Real.cosh y + Real.cosh b : ℝ) : ℂ) := by
  let f (y : ℝ) := Complex.exp (2 * Complex.I * t * y) /
    ((Real.cosh y + Real.cosh b : ℝ) : ℂ)
  change Integrable f at hf
  have href : (∫ y in Iic (0 : ℝ), f y) = ∫ y in Ioi (0 : ℝ), f (-y) := by
    simpa only [neg_zero] using (integral_comp_neg_Ioi 0 f).symm
  have hp : IntegrableOn f (Ioi 0) := hf.integrableOn
  have hn : IntegrableOn (fun y ↦ f (-y)) (Ioi 0) := hf.comp_neg.integrableOn
  calc
    _ = (∫ y in Ioi (0 : ℝ), f y) + ∫ y in Iic (0 : ℝ), f y := by
      simpa only [compl_Ioi] using (integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hf).symm
    _ = ∫ y in Ioi (0 : ℝ), f y + f (-y) := by rw [href, integral_add hp hn]
    _ = _ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      simp only [f, Real.cosh_neg, Complex.ofReal_neg, mul_neg, Complex.cosh]
      ring

#check integral_exp_eq_two_mul_cosh
#print axioms integral_exp_eq_two_mul_cosh

end GoldbachBelowTwo.Hydra051.EKLimit
