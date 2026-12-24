import Mathlib

/-!
# R6 c03. Compactly supported Euclidean integration by parts on ℂ

The derivatives are real Fréchet derivatives, the product is complex bilinear, and
the measure is volume on ℂ. No conditions on F away from the support of G are needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open scoped ContDiff
open MeasureTheory Filter Topology Set
namespace GoldbachBelowTwo.Hydra051.Independent.R6.C3

variable {F G : ℂ → ℂ}

/-- The product is continuous even if the left factor is arbitrary off the right support. -/
theorem integrable_mul_of_tsupport (hF : ∀ z ∈ tsupport G, ContinuousAt F z)
    (hG : Continuous G) (hc : HasCompactSupport G) :
    Integrable (fun z ↦ F z * G z) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (hc.mul_left (f := F))
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ tsupport G
  · exact (hF z hz).mul hG.continuousAt
  · apply (continuousAt_const (y := (0 : ℂ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    change G y = 0 at hy
    simp [hy]

/-- One derivative moves from the test function to a locally C¹ coefficient. -/
theorem first_ibp (hF : ∀ z ∈ tsupport G, ContDiffAt ℝ 1 F z)
    (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) (v : ℂ) :
    Integrable (fun z ↦ F z * fderiv ℝ G z v) ∧
    Integrable (fun z ↦ fderiv ℝ F z v * G z) ∧
    (∫ z : ℂ, F z * fderiv ℝ G z v) = -∫ z : ℂ, fderiv ℝ F z v * G z := by
  have h0 := integrable_mul_of_tsupport
    (fun z hz ↦ (hF z hz).continuousAt) hG.continuous hc
  have h1 : Integrable (fun z ↦ F z * fderiv ℝ G z v) :=
    integrable_mul_of_tsupport
      (fun z hz ↦ (hF z (tsupport_fderiv_apply_subset ℝ v hz)).continuousAt)
      ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
  have h2 : Integrable (fun z ↦ fderiv ℝ F z v * G z) :=
    integrable_mul_of_tsupport (F := fun z ↦ fderiv ℝ F z v)
      (fun z hz ↦ ((hF z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
      hG.continuous hc
  exact ⟨h1, h2, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := F) (g := G) (v := v) h2 h1 h0
    (fun z hz ↦ (hF z hz).differentiableAt one_ne_zero)
    (fun z _ ↦ hG.differentiable one_ne_zero z)⟩

/-- Evaluate the Hessian on the ordered pair of real directions (v,w). -/
theorem second_apply {z : ℂ} (hF : ContDiffAt ℝ 2 F z) (v w : ℂ) :
    iteratedFDeriv ℝ 2 F z ![v, w] = fderiv ℝ (fun y ↦ fderiv ℝ F y w) z v := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ F) z := hF.fderiv_right (by norm_num)
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply (hd.differentiableAt one_ne_zero)
    (differentiableAt_const w)]
  simp

/-- Two integrations by parts reverse the order of the two directions.
Only pointwise C² at every point of the topological support is required of F. -/
theorem mixed_ibp (hF : ∀ z ∈ tsupport G, ContDiffAt ℝ 2 F z)
    (hG : ContDiff ℝ 2 G) (hc : HasCompactSupport G) (v w : ℂ) :
    Integrable (fun z ↦ F z * iteratedFDeriv ℝ 2 G z ![v, w]) ∧
    Integrable (fun z ↦ iteratedFDeriv ℝ 2 F z ![w, v] * G z) ∧
    (∫ z : ℂ, F z * iteratedFDeriv ℝ 2 G z ![v, w]) =
      ∫ z : ℂ, iteratedFDeriv ℝ 2 F z ![w, v] * G z := by
  have hDG : ContDiff ℝ 1 (fun z ↦ fderiv ℝ G z w) :=
    (hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hDF : ∀ z ∈ tsupport G, ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ F y v) z :=
    fun z hz ↦ ((hF z hz).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  obtain ⟨hl, _, e₁⟩ := first_ibp (F := F)
    (fun z hz ↦ (hF z (tsupport_fderiv_apply_subset ℝ w hz)).of_le (by norm_num))
    hDG (hc.fderiv_apply ℝ w) v
  obtain ⟨_, hr, e₂⟩ := first_ibp hDF (hG.of_le (by norm_num)) hc w
  have left : (fun z ↦ F z * iteratedFDeriv ℝ 2 G z ![v, w]) =
      fun z ↦ F z * fderiv ℝ (fun y ↦ fderiv ℝ G y w) z v := by
    funext z
    rw [second_apply hG.contDiffAt]
  have right : (fun z ↦ iteratedFDeriv ℝ 2 F z ![w, v] * G z) =
      fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ F y v) z w * G z := by
    funext z
    by_cases hz : z ∈ tsupport G
    · rw [second_apply (hF z hz)]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [left, right]
  exact ⟨hl, hr, e₁.trans ((congrArg Neg.neg e₂).trans (neg_neg _))⟩

/-- Directional Green identity for a coefficient smooth on an open neighborhood
of the support. The test function is globally smooth and compactly supported. -/
theorem second_ibp_on {s : Set ℂ} (hs : IsOpen s) (hsG : tsupport G ⊆ s)
    (hF : ContDiffOn ℝ ∞ F s) (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) (v : ℂ) :
    Integrable (fun z ↦ F z * iteratedFDeriv ℝ 2 G z ![v, v]) ∧
    Integrable (fun z ↦ iteratedFDeriv ℝ 2 F z ![v, v] * G z) ∧
    (∫ z : ℂ, F z * iteratedFDeriv ℝ 2 G z ![v, v]) =
      ∫ z : ℂ, iteratedFDeriv ℝ 2 F z ![v, v] * G z :=
  mixed_ibp (fun z hz ↦ (hF.contDiffAt (hs.mem_nhds (hsG hz))).of_le (by simp))
    (hG.of_le (by simp)) hc v v

/-- Euclidean second integration by parts with both integrability statements. -/
theorem second_ibp (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hc : HasCompactSupport G) (v : ℂ) :
    Integrable (fun z ↦ F z * iteratedFDeriv ℝ 2 G z ![v, v]) ∧
    Integrable (fun z ↦ iteratedFDeriv ℝ 2 F z ![v, v] * G z) ∧
    (∫ z : ℂ, F z * iteratedFDeriv ℝ 2 G z ![v, v]) =
      ∫ z : ℂ, iteratedFDeriv ℝ 2 F z ![v, v] * G z :=
  second_ibp_on isOpen_univ (subset_univ _) hF.contDiffOn hG hc v

end GoldbachBelowTwo.Hydra051.Independent.R6.C3
