import EKLimit051
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Bilateral Laplace transform of sech on the open strip

Use `x = Real.sigmoid (2 * y)` to pull back the Beta integral with complementary
parameters `(1 + z) / 2` and `1 - (1 + z) / 2`. The same substitution transports
absolute integrability. Both complex powers have positive real bases on the image.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open MeasureTheory Set
namespace GoldbachBelowTwo.Hydra051.EKLimit

private def sechDensity (z : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ ((1 + z) / 2 - 1) * (1 - (x : ℂ)) ^ (1 - (1 + z) / 2 - 1)

/-- At `x = sigmoid (2y)`, multiplying the density by `x` cancels its log `x` term. -/
private theorem sech_density_at (z : ℂ) (y : ℝ) :
    (Real.sigmoid (2 * y) : ℂ) * sechDensity z (Real.sigmoid (2 * y)) =
      Complex.exp (z * y) * Real.exp y := by
  have hp := Real.sigmoid_pos (2 * y)
  have hq := sub_pos.mpr (Real.sigmoid_lt_one (2 * y))
  have hl : Real.log (1 - Real.sigmoid (2 * y)) =
      Real.log (Real.sigmoid (2 * y)) + -(2 * y) := by
    rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg,
      Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hc : (1 : ℂ) - Real.sigmoid (2 * y) = ((1 - Real.sigmoid (2 * y) : ℝ) : ℂ) := by simp
  have hp' := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [sechDensity, hc, Complex.cpow_def_of_ne_zero hp',
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'), ← Complex.exp_add]
  conv_lhs => lhs; rw [← Complex.exp_log hp']
  rw [← Complex.exp_add, ← Complex.ofReal_log hp.le, ← Complex.ofReal_log hq.le, hl,
    Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem sech_scale (y : ℝ) :
    2 * (1 - Real.sigmoid (2 * y)) * Real.exp y = (Real.cosh y)⁻¹ := by
  rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg, Real.cosh_eq, Real.exp_neg,
    two_mul y, Real.exp_add]
  have hy := Real.exp_pos y
  field_simp
  ring

/-- Include the factor two from the inner derivative before simplifying the kernel. -/
private theorem sech_pullback (z : ℂ) (y : ℝ) :
    (Real.sigmoid (2 * y) * (1 - Real.sigmoid (2 * y)) * 2) •
      sechDensity z (Real.sigmoid (2 * y)) = Complex.exp (z * y) / (Real.cosh y : ℂ) := by
  have hs : (2 : ℂ) * (1 - Real.sigmoid (2 * y)) * Real.exp y = (Real.cosh y : ℂ)⁻¹ := by
    exact_mod_cast sech_scale y
  rw [Complex.real_smul]
  push_cast
  calc
    _ = 2 * (1 - (Real.sigmoid (2 * y) : ℂ)) *
        ((Real.sigmoid (2 * y) : ℂ) * sechDensity z (Real.sigmoid (2 * y))) := by ring
    _ = Complex.exp (z * y) * (2 * (1 - (Real.sigmoid (2 * y) : ℂ)) * Real.exp y) := by
      rw [sech_density_at]; ring
    _ = _ := by rw [hs, div_eq_mul_inv, Complex.ofReal_cosh]

/-- The change of variables is on the whole line; neither endpoint is evaluated. -/
private theorem sech_beta {z : ℂ} (hp : 0 < ((1 + z) / 2).re)
    (hq : 0 < (1 - (1 + z) / 2).re) :
    Integrable (fun y : ℝ ↦ Complex.exp (z * y) / (Real.cosh y : ℂ)) ∧
    (∫ y : ℝ, Complex.exp (z * y) / (Real.cosh y : ℂ)) =
      Complex.betaIntegral ((1 + z) / 2) (1 - (1 + z) / 2) := by
  have hb : IntegrableOn (sechDensity z) (Ioo 0 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
    exact Complex.betaIntegral_convergent hp hq
  let f : ℝ → ℝ := fun y ↦ Real.sigmoid (2 * y)
  have hr : f '' univ = Ioo 0 1 := by
    have hsur : Function.Surjective (fun y : ℝ ↦ 2 * y) := fun x ↦ ⟨x / 2, by ring⟩
    rw [image_univ]
    exact (hsur.range_comp Real.sigmoid).trans Real.range_sigmoid
  have hm : MonotoneOn f univ := by
    intro x _ y _ hxy
    exact Real.sigmoid_monotone (mul_le_mul_of_nonneg_left hxy (by norm_num : (0 : ℝ) ≤ 2))
  have hd : ∀ y ∈ univ, HasDerivWithinAt f
      (Real.sigmoid (2 * y) * (1 - Real.sigmoid (2 * y)) * 2) univ y := by
    intro y _
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 y := by
      simpa using (hasDerivAt_id' y).const_mul (2 : ℝ)
    exact ((Real.hasDerivAt_sigmoid (2 * y)).comp y h2).hasDerivWithinAt
  have hi := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    MeasurableSet.univ hd hm (sechDensity z)
  have hv := integral_image_eq_integral_deriv_smul_of_monotoneOn
    MeasurableSet.univ hd hm (sechDensity z)
  rw [hr, integrableOn_univ] at hi
  rw [hr, Measure.restrict_univ] at hv
  simp only [f, sech_pullback] at hi hv
  refine ⟨hi.mp hb, ?_⟩
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact hv.symm

private theorem sech_params {z : ℂ} (hz : |z.re| < 1) :
    0 < ((1 + z) / 2).re ∧ 0 < (1 - (1 + z) / 2).re := by
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
  constructor <;> linarith only [(abs_lt.mp hz).1, (abs_lt.mp hz).2]

/-- Absolute integrability of the exponentially tilted sech on the full open strip. -/
theorem integrable_exp_div_cosh {z : ℂ} (hz : |z.re| < 1) :
    Integrable (fun y : ℝ ↦ Complex.exp (z * y) / (Real.cosh y : ℂ)) :=
  (sech_beta (sech_params hz).1 (sech_params hz).2).1

/-- The bilateral Laplace transform of sech, including the central value `z = 0`. -/
theorem integral_exp_div_cosh {z : ℂ} (hz : |z.re| < 1) :
    (∫ y : ℝ, Complex.exp (z * y) / (Real.cosh y : ℂ)) =
      Real.pi / Complex.cos (Real.pi * z / 2) := by
  obtain ⟨hp, hq⟩ := sech_params hz
  rw [(sech_beta hp hq).2, Complex.betaIntegral_eq_Gamma_mul_div _ _ hp hq,
    show (1 + z) / 2 + (1 - (1 + z) / 2) = 1 by ring, Complex.Gamma_one, div_one,
    Complex.Gamma_mul_Gamma_one_sub,
    show (Real.pi : ℂ) * ((1 + z) / 2) = Real.pi * z / 2 + Real.pi / 2 by ring,
    Complex.sin_add_pi_div_two]

#print axioms integrable_exp_div_cosh
#print axioms integral_exp_div_cosh

end GoldbachBelowTwo.Hydra051.EKLimit
