import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Hyperbolic area in complex coordinates, without any regularity condition on the integrand. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane NNReal
open MeasureTheory UpperHalfPlane

namespace GoldbachBelowTwo.Hydra051.Independent.R6.C4

private abbrev areaDensity (z : ℍ) : ℝ≥0 := (1 / NNReal.mk z.im z.im_pos.le) ^ 2

private lemma measurable_areaDensity : Measurable areaDensity := by
  apply Continuous.measurable
  unfold areaDensity
  refine .pow (.div₀ continuous_const ?_ ?_) _
  · exact continuous_im.subtype_mk _
  · exact fun z => NNReal.ne_iff.mp z.im_ne_zero

private lemma coe_preserving :
    MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict {z : ℂ | 0 < z.im}) :=
  ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap, range_coe]⟩

private lemma weighted_comp (F : ℍ → ℂ) :
    (fun w : ℍ => areaDensity w • F w) =
      (fun z : ℂ => F (ofComplex z) / (z.im : ℂ) ^ 2) ∘ UpperHalfPlane.coe := by
  funext w
  simp [areaDensity, NNReal.smul_def, Complex.real_smul, div_eq_mul_inv, mul_comm]

/-- Hyperbolic area on the entire upper half-plane, in complex Lebesgue coordinates.
Neither measurability nor integrability of F is required. -/
theorem integral_eq_setIntegral (F : ℍ → ℂ) :
    (∫ z : ℍ, F z) =
      ∫ z : ℂ in {z : ℂ | 0 < z.im}, F (UpperHalfPlane.ofComplex z) / (z.im : ℂ) ^ 2 := by
  rw [UpperHalfPlane.volume_def, integral_withDensity_eq_integral_smul measurable_areaDensity F,
    weighted_comp]
  exact coe_preserving.integral_comp measurableEmbedding_coe
    (fun z : ℂ => F (ofComplex z) / (z.im : ℂ) ^ 2)

/-- The same coordinate change detects integrability in both directions. -/
theorem integrable_iff_integrableOn (F : ℍ → ℂ) :
    Integrable F ↔ IntegrableOn (fun z : ℂ => F (UpperHalfPlane.ofComplex z) / (z.im : ℂ) ^ 2)
      {z : ℂ | 0 < z.im} := by
  rw [UpperHalfPlane.volume_def, integrable_withDensity_iff_integrable_smul measurable_areaDensity,
    weighted_comp]
  exact coe_preserving.integrable_comp_emb measurableEmbedding_coe

/-- The area density is strictly positive on ℍ, so no extra null sets appear. -/
theorem comap_absolutelyContinuous_volume :
    volume.comap UpperHalfPlane.coe ≪ (volume : Measure ℍ) := by
  rw [UpperHalfPlane.volume_def]
  refine withDensity_absolutelyContinuous' measurable_areaDensity.coe_nnreal_ennreal.aemeasurable ?_
  refine Filter.Eventually.of_forall fun z => ?_
  rw [Ne, ENNReal.coe_eq_zero]
  exact pow_ne_zero _ (div_ne_zero one_ne_zero (NNReal.ne_iff.mp z.im_ne_zero))

/-- Every nonempty open set in ℍ has positive hyperbolic area. -/
instance volume_isOpenPosMeasure : (volume : Measure ℍ).IsOpenPosMeasure where
  open_pos s hs hne hzero := by
    have hpos := Measure.IsOpenPosMeasure.comap (volume : Measure ℂ) isOpenEmbedding_coe
    exact hpos.open_pos s hs hne
      (comap_absolutelyContinuous_volume hzero)

private lemma coe_preserving_on (s : Set ℍ) :
    MeasurePreserving UpperHalfPlane.coe ((volume.comap UpperHalfPlane.coe).restrict s)
      (volume.restrict (UpperHalfPlane.coe '' s)) := by
  have h := coe_preserving.restrict_image_emb measurableEmbedding_coe s
  have hsub : UpperHalfPlane.coe '' s ⊆ {z : ℂ | 0 < z.im} := by
    rintro _ ⟨w, _, rfl⟩
    exact w.im_pos
  rwa [Measure.restrict_restrict_of_subset hsub] at h

/-- The formula also holds on arbitrary subsets, including fundamental domains. -/
theorem setIntegral_eq_setIntegral_image (s : Set ℍ) (F : ℍ → ℂ) :
    (∫ z in s, F z) =
      ∫ z in UpperHalfPlane.coe '' s, F (ofComplex z) / (z.im : ℂ) ^ 2 := by
  rw [UpperHalfPlane.volume_def, restrict_withDensity' s,
    integral_withDensity_eq_integral_smul measurable_areaDensity F, weighted_comp]
  exact (coe_preserving_on s).integral_comp measurableEmbedding_coe
    (fun z : ℂ => F (ofComplex z) / (z.im : ℂ) ^ 2)

/-- Local integrability in the two coordinate systems agrees. -/
theorem integrableOn_iff_integrableOn_image (s : Set ℍ) (F : ℍ → ℂ) :
    IntegrableOn F s ↔ IntegrableOn (fun z : ℂ => F (ofComplex z) / (z.im : ℂ) ^ 2)
      (UpperHalfPlane.coe '' s) := by
  rw [IntegrableOn, UpperHalfPlane.volume_def, restrict_withDensity' s,
    integrable_withDensity_iff_integrable_smul measurable_areaDensity, weighted_comp]
  exact (coe_preserving_on s).integrable_comp_emb measurableEmbedding_coe

/-- Cancel the height squared before integrating, without splitting a Bochner integral. -/
theorem setIntegral_im_sq_mul (s : Set ℍ) (G : ℂ → ℂ) :
    (∫ w in s, (w.im : ℂ) ^ 2 * G w) = ∫ z in UpperHalfPlane.coe '' s, G z := by
  rw [← (coe_preserving_on s).integral_comp measurableEmbedding_coe G,
    UpperHalfPlane.volume_def, restrict_withDensity' s,
    integral_withDensity_eq_integral_smul measurable_areaDensity]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun w => ?_
  simp [areaDensity, NNReal.smul_def, Complex.real_smul, w.im_ne_zero]

end GoldbachBelowTwo.Hydra051.Independent.R6.C4
