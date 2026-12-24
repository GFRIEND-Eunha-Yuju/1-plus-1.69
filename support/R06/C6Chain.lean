import Mathlib

/-! Real second derivatives through a real coordinate on the complex plane.
Both slots are real directions, even when their values are written as complex numbers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped ContDiff
open Filter Topology
namespace GoldbachBelowTwo.Hydra051.Independent.R6.C6

/-- Fix the second slot before differentiating the first derivative. -/
private theorem second_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {z : ℂ} (h : ContDiffAt ℝ 2 f z) (u v : ℂ) :
    iteratedFDeriv ℝ 2 f z ![u, v] =
      fderiv ℝ (fun w => fderiv ℝ f w v) z u := by
  have h1 := h.differentiableAt_iteratedFDeriv (m := 1) (by norm_num)
  rw [h1.iteratedFDeriv_succ_apply_left' (m := ![u, v])]
  simp only [iteratedFDeriv_one_apply]
  rfl

variable {A : ℂ → ℝ} {φ : ℝ → ℂ} {z : ℂ}

/-- The mixed real Hessian chain rule needs only local order-two regularity. -/
theorem chain_mixed (hA : ContDiffAt ℝ 2 A z) (hφ : ContDiffAt ℝ 2 φ (A z)) (u v : ℂ) :
    iteratedFDeriv ℝ 2 (φ ∘ A) z ![u, v] =
      deriv (deriv φ) (A z) * (fderiv ℝ A z u : ℂ) * (fderiv ℝ A z v : ℂ) +
        deriv φ (A z) * (iteratedFDeriv ℝ 2 A z ![u, v] : ℂ) := by
  have hd := hA.differentiableAt (by norm_num)
  have hdv : DifferentiableAt ℝ (fun w => fderiv ℝ A w v) z :=
    (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.clm_apply
      (differentiableAt_const v)
  have hdφ := (hφ.derivWithin (m := 1) (by norm_num)).differentiableAt_one
  -- The first derivative identity must hold near z to be differentiated at z.
  have hg : (fun w => fderiv ℝ (φ ∘ A) w v) =ᶠ[𝓝 z]
      (fun w => fderiv ℝ A w v • (deriv φ ∘ A) w) := by
    filter_upwards [hA.eventually (by simp),
      hA.continuousAt.eventually (hφ.eventually (by simp))] with w hw hwφ
    rw [fderiv_comp w (hwφ.differentiableAt (by norm_num)) (hw.differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv]
    rfl
  rw [second_apply (hφ.comp z hA), second_apply hA, hg.fderiv_eq,
    fderiv_fun_smul hdv (hdφ.comp z hd), fderiv_comp z hdφ hd]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, Function.comp_apply, Complex.real_smul]
  ring

/-- Diagonal specialization for global C² outer functions. -/
theorem chain_diag_two (hA : ContDiffAt ℝ 2 A z) (hφ : ContDiff ℝ 2 φ) (v : ℂ) :
    iteratedFDeriv ℝ 2 (φ ∘ A) z ![v, v] =
      deriv (deriv φ) (A z) * (fderiv ℝ A z v : ℂ) ^ 2 +
        deriv φ (A z) * (iteratedFDeriv ℝ 2 A z ![v, v] : ℂ) := by
  simpa only [pow_two, mul_assoc] using chain_mixed hA hφ.contDiffAt v v

/-- Smooth diagonal chain rule with the real scalar factors cast to ℂ. -/
theorem chain_diag (hA : ContDiffAt ℝ ∞ A z) (hφ : ContDiff ℝ ∞ φ) (v : ℂ) :
    iteratedFDeriv ℝ 2 (φ ∘ A) z ![v, v] =
      deriv (deriv φ) (A z) * (fderiv ℝ A z v : ℂ) ^ 2 +
        deriv φ (A z) * (iteratedFDeriv ℝ 2 A z ![v, v] : ℂ) :=
  chain_diag_two (hA.of_le (by simp)) (hφ.of_le (by simp)) v

theorem continuous_deriv_of_smooth (hφ : ContDiff ℝ ∞ φ) : Continuous (deriv φ) :=
  hφ.continuous_deriv (by simp)

theorem continuous_second_deriv_of_smooth (hφ : ContDiff ℝ ∞ φ) :
    Continuous (deriv (deriv φ)) :=
  continuous_deriv_of_smooth (contDiff_infty_iff_deriv.mp hφ).2

end GoldbachBelowTwo.Hydra051.Independent.R6.C6
