import EKLimit051

/-! Change of variables by the sum and difference on the real plane. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open MeasureTheory
namespace GoldbachBelowTwo.Hydra051.EKLimit

private def sumDiffLinear : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  map_add' p q := by apply Prod.ext <;> simp <;> ring
  map_smul' c p := by apply Prod.ext <;> simp <;> ring

/-- Squaring the map gives `2 • id` in dimension two. -/
private theorem sumDiffLinear_abs_det : |LinearMap.det sumDiffLinear| = 2 := by
  have h : sumDiffLinear.comp sumDiffLinear =
      (2 : ℝ) • (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := by
    apply LinearMap.ext
    intro p
    apply Prod.ext <;> simp [sumDiffLinear] <;> ring
  apply (sq_eq_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
  rw [sq_abs, pow_two, ← LinearMap.det_comp, h, LinearMap.det_smul,
    LinearMap.det_id, Module.finrank_prod, Module.finrank_self, mul_one]

private theorem sumDiffLinear_det_ne : LinearMap.det sumDiffLinear ≠ 0 := by
  intro h
  have hd := sumDiffLinear_abs_det
  norm_num [h] at hd

private theorem sumDiffLinear_emb : MeasurableEmbedding sumDiffLinear :=
  (sumDiffLinear.equivOfDetNeZero sumDiffLinear_det_ne).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding

private theorem sumDiffLinear_map : Measure.map sumDiffLinear volume =
    ENNReal.ofReal ((2 : ℝ)⁻¹) • (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume sumDiffLinear_det_ne,
    abs_inv, sumDiffLinear_abs_det]

/-- Absolute integrability transfers in both directions, with no measurability premise. -/
theorem integrable_sum_diff_iff (F : ℝ × ℝ → ℂ) :
    Integrable (fun q : ℝ × ℝ ↦ F (q.1 + q.2, q.1 - q.2)) ↔ Integrable F := by
  change Integrable (F ∘ sumDiffLinear) ↔ Integrable F
  rw [← sumDiffLinear_emb.integrable_map_iff, sumDiffLinear_map]
  exact integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top

theorem integrable_sum_diff {F : ℝ × ℝ → ℂ} (hF : Integrable F) :
    Integrable (fun q : ℝ × ℝ ↦ F (q.1 + q.2, q.1 - q.2)) :=
  (integrable_sum_diff_iff F).mpr hF

/-- Real scalar version. The equality also holds for nonintegrable functions under
mathlib's convention for the Bochner integral. -/
theorem integral_sum_diff_real (F : ℝ × ℝ → ℂ) :
    (∫ p : ℝ × ℝ, F p) = (2 : ℝ) • ∫ q : ℝ × ℝ, F (q.1 + q.2, q.1 - q.2) := by
  change (∫ p, F p) = (2 : ℝ) • ∫ q, F (sumDiffLinear q)
  rw [← sumDiffLinear_emb.integral_map, sumDiffLinear_map, integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), smul_smul,
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

/-- Sum/difference change of variables with the natural-number scalar `2`. -/
theorem integral_sum_diff (F : ℝ × ℝ → ℂ) :
    (∫ p : ℝ × ℝ, F p) = 2 • ∫ q : ℝ × ℝ, F (q.1 + q.2, q.1 - q.2) := by
  simpa only [two_smul ℝ, two_smul ℕ] using integral_sum_diff_real F

#print axioms integrable_sum_diff_iff
#print axioms integrable_sum_diff
#print axioms integral_sum_diff_real
#print axioms integral_sum_diff

end GoldbachBelowTwo.Hydra051.EKLimit
