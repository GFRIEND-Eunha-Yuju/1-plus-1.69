import C10Extension
import Radial6

/-! Specialization to the R6 profile, with the local equality needed for
the project's second derivatives. No integration lemma is used. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open scoped ContDiff UpperHalfPlane
open Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral

namespace GoldbachBelowTwo.Hydra051.Independent.R6.C10

variable {φ : ℝ → ℂ} (w : ℍ)

/-- The three test-function requirements in the order used by R6.C3. -/
theorem profile_extension (hφ : Profile φ) :
    ContDiff ℝ ∞ (G φ w) ∧ HasCompactSupport (G φ w) ∧
      tsupport (G φ w) ⊆ {v : ℂ | 0 < v.im} := by
  obtain ⟨hs, r, hr, hcut⟩ := hφ
  exact radial_extension w hs (Real.one_lt_cosh.mpr hr.ne') hcut

variable (φ)

theorem G_coe_K (u : ℍ) : G φ w (u : ℂ) = K φ u w :=
  G_coe φ w u

theorem G_coe_K_swap (u : ℍ) : G φ w (u : ℂ) = K φ w u := by
  rw [G_coe, K, dist_comm u w]

/-- Agreement with the chart kernel is local in ℂ, so it survives the two
real derivatives in the definition of the hyperbolic Laplacian. -/
theorem laplacian_G_eq_K {z : ℂ} (hz : 0 < z.im) :
    laplacian (G φ w) z =
      laplacian (fun v : ℂ => K φ (UpperHalfPlane.ofComplex v) w) z := by
  have h : G φ w =ᶠ[𝓝 z] (fun v : ℂ => K φ (UpperHalfPlane.ofComplex v) w) :=
    G_eventuallyEq φ w hz
  unfold laplacian
  rw [(h.iteratedFDeriv ℝ 2).eq_of_nhds]

end GoldbachBelowTwo.Hydra051.Independent.R6.C10
