import C5Radial
import Radial6

/-! Local chart and sign checks for the project kernel.
The first two lemmas only use local equality. The last is coefficient
algebra. The differentiation of a composite profile is a separate step. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open scoped UpperHalfPlane
open Filter Topology GoldbachBelowTwo.V7Port.Spectral

namespace GoldbachBelowTwo.Hydra051.Independent.R6.C5

variable (p : ℝ → ℂ) (w : ℍ) {z : ℂ}

theorem K_eventuallyEq (hz : 0 < z.im) :
    (fun u : ℂ => K p (UpperHalfPlane.ofComplex u) w) =ᶠ[𝓝 z] p ∘ A w :=
  (A_eventuallyEq_cosh_dist w hz).symm.mono fun _ hu => congrArg p hu

theorem laplacian_K_chart (hz : 0 < z.im) :
    laplacian (fun u : ℂ => K p (UpperHalfPlane.ofComplex u) w) z =
      laplacian (p ∘ A w) z := by
  unfold laplacian
  rw [((K_eventuallyEq p w hz).iteratedFDeriv ℝ 2).eq_of_nhds]

/-- Collapse the expanded coefficients to the project's signed radial operator. -/
theorem radial_coefficients (hz : 0 < z.im) :
    -(z.im : ℂ)^2 *
      ((((fderiv ℝ (A w) z 1 : ℂ)^2 + (fderiv ℝ (A w) z Complex.I : ℂ)^2)) *
          deriv (deriv p) (A w z) +
        (((iteratedFDeriv ℝ 2 (A w) z) ![1,1] : ℂ) +
          ((iteratedFDeriv ℝ 2 (A w) z) ![Complex.I,Complex.I] : ℂ)) * deriv p (A w z)) =
      K (radial p) (UpperHalfPlane.ofComplex z) w := by
  have hg := congrArg Complex.ofReal (grad_sq_A w hz)
  have ht := congrArg Complex.ofReal (hessian_trace_A w hz)
  push_cast at hg ht
  unfold K
  rw [← A_eq_cosh_dist w hz]
  unfold radial
  rw [← hg, ← ht]
  ring

end GoldbachBelowTwo.Hydra051.Independent.R6.C5
