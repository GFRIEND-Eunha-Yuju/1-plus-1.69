import EKLimit051
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Logistic substitution for the unshifted hyperbolic kernel

The substitution is `x = Real.sigmoid y`. The open image avoids both endpoint
powers. We transfer integrability as well as the integral, without using reflection.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open MeasureTheory Set
namespace GoldbachBelowTwo.Hydra051.EKLimit

/-- The integrand of `Complex.betaIntegral (1 + z) (1 - z)`. -/
def logisticBetaDensity (z : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (1 + z - 1) * (1 - (x : ℂ)) ^ (1 - z - 1)

/-- Both bases are positive reals: no complex logarithm of a quotient is needed. -/
theorem logisticBetaDensity_sigmoid (z : ℂ) (y : ℝ) :
    logisticBetaDensity z (Real.sigmoid y) = Complex.exp (z * y) := by
  have hp := Real.sigmoid_pos y
  have hq := sub_pos.mpr (Real.sigmoid_lt_one y)
  have hl : Real.log (1 - Real.sigmoid y) = Real.log (Real.sigmoid y) + -y := by
    rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg y,
      Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hc : (1 : ℂ) - Real.sigmoid y = ((1 - Real.sigmoid y : ℝ) : ℂ) := by simp
  rw [logisticBetaDensity, hc, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'), ← Complex.exp_add,
    ← Complex.ofReal_log hp.le, ← Complex.ofReal_log hq.le, hl, Complex.ofReal_add,
    Complex.ofReal_neg]
  congr 1
  ring

/-- Twice the derivative, in the normalization of the hyperbolic integral. -/
theorem sigmoid_jacobian_cosh (y : ℝ) :
    Real.sigmoid y * (1 - Real.sigmoid y) * 2 = (1 + Real.cosh y)⁻¹ := by
  have he := Real.exp_pos y
  rw [← Real.sigmoid_neg, Real.sigmoid_def, Real.sigmoid_def, neg_neg,
    Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

/-- Apply the real Jacobian to twice the complex beta density. -/
theorem logistic_beta_pullback (z : ℂ) (y : ℝ) :
    (Real.sigmoid y * (1 - Real.sigmoid y)) •
        ((2 : ℂ) * logisticBetaDensity z (Real.sigmoid y)) =
      Complex.exp (z * y) / ((1 + Real.cosh y : ℝ) : ℂ) := by
  have hj : ((Real.sigmoid y * (1 - Real.sigmoid y) : ℝ) : ℂ) * 2 =
      ((1 + Real.cosh y : ℝ) : ℂ)⁻¹ := by
    exact_mod_cast sigmoid_jacobian_cosh y
  rw [Complex.real_smul, ← mul_assoc, hj, logisticBetaDensity_sigmoid, div_eq_mul_inv, mul_comm]

/-- The same substitution transports the L¹ statement and the value. -/
theorem integrable_integral_logistic {z : ℂ} (hz : |z.re| < 1) :
    Integrable (fun y : ℝ ↦ Complex.exp (z * y) / ((1 + Real.cosh y : ℝ) : ℂ)) ∧
    (∫ y : ℝ, Complex.exp (z * y) / ((1 + Real.cosh y : ℝ) : ℂ)) =
      2 * Complex.betaIntegral (1 + z) (1 - z) := by
  have hp : 0 < (1 + z).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith only [(abs_lt.mp hz).1]
  have hq : 0 < (1 - z).re := by
    rw [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr (abs_lt.mp hz).2
  have hb : IntegrableOn (logisticBetaDensity z) (Ioo 0 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
    exact Complex.betaIntegral_convergent hp hq
  have hd : ∀ y ∈ (univ : Set ℝ), HasDerivWithinAt Real.sigmoid
      (Real.sigmoid y * (1 - Real.sigmoid y)) univ y :=
    fun y _ ↦ (Real.hasDerivAt_sigmoid y).hasDerivWithinAt
  have hi := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    MeasurableSet.univ hd (Real.sigmoid_monotone.monotoneOn univ) (fun x ↦ 2 * logisticBetaDensity z x)
  have hv := integral_image_eq_integral_deriv_smul_of_monotoneOn
    MeasurableSet.univ hd (Real.sigmoid_monotone.monotoneOn univ) (fun x ↦ 2 * logisticBetaDensity z x)
  rw [image_univ, Real.range_sigmoid, integrableOn_univ] at hi
  rw [image_univ, Real.range_sigmoid, Measure.restrict_univ, integral_const_mul] at hv
  simp_rw [logistic_beta_pullback] at hi hv
  refine ⟨hi.mp (Integrable.const_mul hb (2 : ℂ)), ?_⟩
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact hv.symm

/-- Absolute integrability across the full open strip. -/
theorem integrable_logistic {z : ℂ} (hz : |z.re| < 1) :
    Integrable (fun y : ℝ ↦ Complex.exp (z * y) / ((1 + Real.cosh y : ℝ) : ℂ)) :=
  (integrable_integral_logistic hz).1

/-- The unshifted hyperbolic integral, before any Gamma identities. -/
theorem integral_logistic_eq_beta {z : ℂ} (hz : |z.re| < 1) :
    (∫ y : ℝ, Complex.exp (z * y) / ((1 + Real.cosh y : ℝ) : ℂ)) =
      2 * Complex.betaIntegral (1 + z) (1 - z) :=
  (integrable_integral_logistic hz).2

end GoldbachBelowTwo.Hydra051.EKLimit
