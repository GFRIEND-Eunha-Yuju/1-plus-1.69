import Mathlib

/-! Zero extension of a radial kernel in the complex chart of the upper half-plane.
The cutoff controls only the right tail of the profile. There is no assumption on
its support to the left of 1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open scoped ContDiff UpperHalfPlane
open Filter Topology Set

namespace GoldbachBelowTwo.Hydra051.Independent.R6.C10

/-- Zero extension in the first variable, with the second variable fixed at w. -/
def G (φ : ℝ → ℂ) (w : ℍ) (z : ℂ) : ℂ :=
  if 0 < z.im then
    φ (((z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2) / (2 * z.im * w.im))
  else 0

variable (φ : ℝ → ℂ) (w : ℍ) {z : ℂ}

theorem G_of_pos (hz : 0 < z.im) :
    G φ w z = φ (((z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2) / (2 * z.im * w.im)) :=
  ite_eq_left hz

theorem G_of_nonpos (hz : z.im ≤ 0) : G φ w z = 0 :=
  ite_eq_right (not_lt.mpr hz)

theorem G_coe (u : ℍ) : G φ w (u : ℂ) = φ (Real.cosh (dist u w)) := by
  rw [G_of_pos φ w u.im_pos, UpperHalfPlane.cosh_dist']
  rfl

/-- Equality on a full complex neighbourhood, for differentiation in the chart. -/
theorem G_eventuallyEq (hz : 0 < z.im) :
    G φ w =ᶠ[𝓝 z] (fun v : ℂ => φ (Real.cosh (dist (UpperHalfPlane.ofComplex v) w))) := by
  have hp : ∀ᶠ v : ℂ in 𝓝 z, 0 < v.im :=
    Complex.continuous_im.continuousAt.tendsto.eventually (lt_mem_nhds hz)
  refine hp.mono fun v hv => ?_
  simp only [UpperHalfPlane.ofComplex_apply_of_im_pos hv]
  exact G_coe φ w ⟨v, hv⟩

variable {φ} {B : ℝ}

/-- The closed ball is compact in ℍ, so its image is closed even in the ambient ℂ. -/
theorem tsupport_G_subset_ball (hB : 1 < B) (hcut : ∀ t, B ≤ t → φ t = 0) :
    tsupport (G φ w) ⊆ UpperHalfPlane.coe '' Metric.closedBall w (Real.arcosh B) := by
  refine closure_minimal ?_
    ((isCompact_closedBall w (Real.arcosh B)).image UpperHalfPlane.continuous_coe).isClosed
  intro v hv
  have hpos : 0 < v.im := lt_of_not_ge fun h => hv (G_of_nonpos φ w h)
  let u : ℍ := ⟨v, hpos⟩
  refine ⟨u, Metric.mem_closedBall.mpr ?_, rfl⟩
  have hlt : Real.cosh (dist u w) < B :=
    lt_of_not_ge fun h => hv ((G_coe φ w u).trans (hcut _ h))
  have hle := (Real.arcosh_le_arcosh (Real.cosh_pos _) (zero_lt_one.trans hB)).mpr hlt.le
  rwa [Real.arcosh_cosh dist_nonneg] at hle

theorem hasCompactSupport_G (hB : 1 < B) (hcut : ∀ t, B ≤ t → φ t = 0) :
    HasCompactSupport (G φ w) :=
  ((isCompact_closedBall w (Real.arcosh B)).image UpperHalfPlane.continuous_coe).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_G_subset_ball w hB hcut)

theorem tsupport_G_subset (hB : 1 < B) (hcut : ∀ t, B ≤ t → φ t = 0) :
    tsupport (G φ w) ⊆ {v : ℂ | 0 < v.im} := by
  intro v hv
  obtain ⟨u, _, rfl⟩ := tsupport_G_subset_ball w hB hcut hv
  exact u.im_pos

/-- In particular this holds on the real axis, where pointwise vanishing alone
would not justify differentiating the extension. -/
theorem G_eventuallyEq_zero (hB : 1 < B) (hcut : ∀ t, B ≤ t → φ t = 0) (hz : z.im ≤ 0) :
    G φ w =ᶠ[𝓝 z] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun h => (not_lt.mpr hz) (tsupport_G_subset w hB hcut h)

theorem contDiffAt_G_of_pos (hφ : ContDiff ℝ ∞ φ) (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ (G φ w) z := by
  have hr : ContDiffAt ℝ ∞ Complex.re z := Complex.reCLM.contDiff.contDiffAt
  have hi : ContDiffAt ℝ ∞ Complex.im z := Complex.imCLM.contDiff.contDiffAt
  have hnum : ContDiffAt ℝ ∞
      (fun u : ℂ => (u.re - w.re) ^ 2 + u.im ^ 2 + w.im ^ 2) z :=
    (((hr.sub contDiffAt_const).pow 2).add (hi.pow 2)).add contDiffAt_const
  have hden : ContDiffAt ℝ ∞ (fun u : ℂ => 2 * u.im * w.im) z :=
    (contDiffAt_const.mul hi).mul contDiffAt_const
  have hn : 2 * z.im * w.im ≠ 0 := (mul_pos (mul_pos zero_lt_two hz) w.im_pos).ne'
  apply (hφ.comp_contDiffAt z (hnum.div hden hn)).congr_of_eventuallyEq
  have hp : ∀ᶠ v : ℂ in 𝓝 z, 0 < v.im :=
    Complex.continuous_im.continuousAt.tendsto.eventually (lt_mem_nhds hz)
  exact hp.mono fun _ hv => G_of_pos φ w hv

theorem contDiff_G (hφ : ContDiff ℝ ∞ φ) (hB : 1 < B) (hcut : ∀ t, B ≤ t → φ t = 0) :
    ContDiff ℝ ∞ (G φ w) := by
  refine contDiff_iff_contDiffAt.mpr fun v => ?_
  rcases lt_or_ge 0 v.im with hv | hv
  · exact contDiffAt_G_of_pos w hφ hv
  · exact (show ContDiffAt ℝ ∞ (0 : ℂ → ℂ) v from contDiffAt_const).congr_of_eventuallyEq
      (G_eventuallyEq_zero w hB hcut hv)

/-- Combined interface for the extension with a cutoff in the cosh coordinate. -/
theorem radial_extension (hφ : ContDiff ℝ ∞ φ) (hB : 1 < B) (hcut : ∀ t, B ≤ t → φ t = 0) :
    ContDiff ℝ ∞ (G φ w) ∧ HasCompactSupport (G φ w) ∧
      tsupport (G φ w) ⊆ {v : ℂ | 0 < v.im} :=
  ⟨contDiff_G w hφ hB hcut, hasCompactSupport_G w hB hcut, tsupport_G_subset w hB hcut⟩

end GoldbachBelowTwo.Hydra051.Independent.R6.C10
