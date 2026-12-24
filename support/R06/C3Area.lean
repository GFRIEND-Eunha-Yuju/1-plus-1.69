import C3Euclidean

/-! # R6 c03. Hyperbolic area cancellation and the negative Euclidean trace. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open scoped ContDiff UpperHalfPlane NNReal
open MeasureTheory Filter Topology Set
namespace GoldbachBelowTwo.Hydra051.Independent.R6.C3

variable {F G : ℂ → ℂ}

/-- The sum of the two negative, real second derivatives in Cartesian coordinates. -/
def negTrace (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(iteratedFDeriv ℝ 2 H z ![1, 1] + iteratedFDeriv ℝ 2 H z ![Complex.I, Complex.I])

/-- Derivatives cannot extend the support of a test function. -/
theorem negTrace_zero {z : ℂ} (hz : z ∉ tsupport G) : negTrace G z = 0 := by
  have hd : iteratedFDeriv ℝ 2 G z = 0 := by
    by_contra h
    exact hz (support_iteratedFDeriv_subset 2 h)
  simp [negTrace, hd]

/-- Sum the two directional identities, including the integrability needed for additivity. -/
theorem negTrace_ibp {s : Set ℂ} (hs : IsOpen s) (hsG : tsupport G ⊆ s)
    (hF : ContDiffOn ℝ ∞ F s) (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) :
    Integrable (fun z ↦ F z * negTrace G z) ∧
    Integrable (fun z ↦ negTrace F z * G z) ∧
    (∫ z : ℂ, F z * negTrace G z) = ∫ z : ℂ, negTrace F z * G z := by
  obtain ⟨hl₁, hr₁, e₁⟩ := second_ibp_on hs hsG hF hG hc 1
  obtain ⟨hl₂, hr₂, e₂⟩ := second_ibp_on hs hsG hF hG hc Complex.I
  simp only [negTrace, mul_neg, neg_mul, mul_add, add_mul]
  refine ⟨(hl₁.add hl₂).neg, (hr₁.add hr₂).neg, ?_⟩
  rw [integral_neg, integral_neg, integral_add hl₁ hl₂, integral_add hr₁ hr₂, e₁, e₂]

private def density (w : ℍ) : ℝ≥0 := (1 / NNReal.mk w.im w.im_pos.le : ℝ≥0) ^ 2

private lemma density_cont : Continuous density := by
  unfold density
  refine .pow (.div₀ continuous_const ?_ ?_) _
  · exact UpperHalfPlane.continuous_im.subtype_mk _
  · exact fun w ↦ NNReal.ne_iff.mp w.im_ne_zero

/-- Multiplication by y² cancels the hyperbolic density on the upper half-plane.
The input is an integrable Euclidean function vanishing at nonpositive heights. -/
theorem area_cancel (hi : Integrable F)
    (hz : ∀ z ∉ UpperHalfPlane.upperHalfPlaneSet, F z = 0) :
    Integrable (fun w : ℍ ↦ (w.im : ℂ) ^ 2 * F w) ∧
    (∫ w : ℍ, (w.im : ℂ) ^ 2 * F w) = ∫ z : ℂ, F z := by
  let H : ℍ → ℂ := fun w ↦ (w.im : ℂ) ^ 2 * F w
  have he := UpperHalfPlane.measurableEmbedding_coe
  have hcancel : (fun w ↦ density w • H w) = F ∘ UpperHalfPlane.coe := by
    funext w
    have hn : (w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.im_ne_zero
    simp only [density, H, NNReal.smul_def, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_mk, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_one, Function.comp_apply]
    field_simp
  change Integrable H volume ∧ (∫ w, H w) = ∫ z, F z
  rw [UpperHalfPlane.volume_def]
  constructor
  · apply (integrable_withDensity_iff_integrable_smul density_cont.measurable).mpr
    change Integrable (fun w ↦ density w • H w) (volume.comap UpperHalfPlane.coe)
    rw [hcancel, ← he.integrable_map_iff, he.map_comap]
    exact hi.restrict
  · refine (integral_withDensity_eq_integral_smul density_cont.measurable H).trans ?_
    rw [hcancel]
    change (∫ w, F (UpperHalfPlane.coe w) ∂volume.comap UpperHalfPlane.coe) = _
    rw [← he.integral_map F, he.map_comap, UpperHalfPlane.range_coe]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hz

end GoldbachBelowTwo.Hydra051.Independent.R6.C3
