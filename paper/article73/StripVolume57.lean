import GoldbachBelowTwo.External.V7Port.Spectral.Automorphic

/-! R57. Hyperbolic area on a half-open rectangle, with the horizontal integral first. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section

open MeasureTheory Set GoldbachBelowTwo.V7Port.Spectral
open scoped UpperHalfPlane NNReal

namespace GoldbachBelowTwo.Hydra051.StripVolume57

private def density (w : ℍ) : ℝ≥0 := (1 / NNReal.mk w.im w.im_pos.le : ℝ≥0) ^ 2

private lemma continuous_density : Continuous density := by
  unfold density
  refine .pow (.div₀ continuous_const ?_ ?_) _
  · exact UpperHalfPlane.continuous_im.subtype_mk _
  · exact fun w ↦ NNReal.ne_iff.mp w.im_ne_zero

private def weighted (u : ℍ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (if hy : 0 < p.2 then ‖u (hpt p.1 p.2 hy)‖ ^ 2 else 0) / p.2 ^ 2

/-- On the positive rectangle the coordinate map loses no part of the measure. -/
private theorem coordinates (u : ℍ → ℂ) {L U : ℝ} (hL : 0 < L) :
    (∫ w in {w : ℍ | w.re ∈ Ioc (0 : ℝ) 1 ∧ w.im ∈ Ioc L U}, ‖u w‖ ^ 2) =
      ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioc L U, weighted u p := by
  let R := Ioc (0 : ℝ) 1 ×ˢ Ioc L U
  let S := Complex.measurableEquivRealProd ⁻¹' R
  have hS : MeasurableSet S :=
    (measurableSet_Ioc.prod measurableSet_Ioc).preimage Complex.measurableEquivRealProd.measurable
  have hsub : S ⊆ range UpperHalfPlane.coe := by
    intro z hz
    exact ⟨⟨z, hL.trans hz.2.1⟩, rfl⟩
  have he := UpperHalfPlane.measurableEmbedding_coe
  rw [UpperHalfPlane.volume_def]
  refine (setIntegral_withDensity_eq_setIntegral_smul (μ := volume.comap UpperHalfPlane.coe)
    continuous_density.measurable (fun w : ℍ ↦ ‖u w‖ ^ 2) (hS.preimage he.measurable)).trans ?_
  calc
    _ = ∫ w in UpperHalfPlane.coe ⁻¹' S,
        weighted u (Complex.measurableEquivRealProd (w : ℂ)) ∂volume.comap UpperHalfPlane.coe := by
      apply integral_congr_ae
      filter_upwards with w
      have hw : hpt w.re w.im w.im_pos = w := UpperHalfPlane.ext w.re_add_im
      simp [weighted, density, w.im_pos, hw, NNReal.smul_def, div_eq_mul_inv, mul_comm]
    _ = ∫ z in S, weighted u (Complex.measurableEquivRealProd z) := by
      rw [← he.setIntegral_map (fun z ↦ weighted u (Complex.measurableEquivRealProd z)) S,
        he.map_comap, Measure.restrict_restrict_of_subset hsub]
    _ = _ := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding (weighted u) R

/-- Clamp the height only to build a continuous extension from the closed rectangle. -/
private lemma weighted_integrable {u : ℍ → ℂ} (hu : Continuous u) {L U : ℝ} (hL : 0 < L) :
    IntegrableOn (weighted u) (Ioc (0 : ℝ) 1 ×ˢ Ioc L U) volume := by
  let y := fun p : ℝ × ℝ ↦ max L p.2
  have hy (p : ℝ × ℝ) : 0 < y p := hL.trans_le (le_max_left _ _)
  let z := fun p : ℝ × ℝ ↦ hpt p.1 (y p) (hy p)
  have hz : Continuous z := by unfold z hpt y; fun_prop
  have hc : Continuous (fun p ↦ ‖u (z p)‖ ^ 2 / y p ^ 2) :=
    ((hu.comp hz).norm.pow 2).div ((continuous_const.max continuous_snd).pow 2)
      (fun p ↦ (sq_pos_of_pos (hy p)).ne')
  have hi := hc.continuousOn.integrableOn_compact
    (μ := volume) ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := L) (b := U)))
  refine (hi.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).congr_fun ?_
    (measurableSet_Ioc.prod measurableSet_Ioc)
  intro p hp
  have hp' : 0 < p.2 := hL.trans hp.2.1
  simp [weighted, z, y, max_eq_right hp.2.1.le, hp']

/-- Invariant area of a continuous squared norm on `(0,1] × (L,U]`, `0 < L ≤ U`.
The integrand is extended by zero at nonpositive heights. No global bound is needed. -/
theorem strip_volume {u : ℍ → ℂ} (hu : Continuous u) {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U) :
    (∫ w in {w : ℍ | w.re ∈ Ioc (0 : ℝ) 1 ∧ w.im ∈ Ioc L U}, ‖u w‖ ^ 2) =
      ∫ y in L..U, (∫ x in (0 : ℝ)..1, if hy : 0 < y then ‖u (hpt x y hy)‖ ^ 2 else 0) /
        y ^ 2 := by
  have hi := weighted_integrable (U := U) hu hL
  rw [coordinates u hL, intervalIntegral.integral_of_le hLU]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_div]
  rfl

#print axioms strip_volume

end GoldbachBelowTwo.Hydra051.StripVolume57
