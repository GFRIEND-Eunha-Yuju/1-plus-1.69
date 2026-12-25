import ThetaBase60

/-! Compact families of residue theta forms admit a common positive quadratic minorant.
The maximum norm is taken on the full signed lattice before restriction to a residue class. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane
namespace GoldbachBelowTwo.Hydra051.ThetaBase60
open SeedMeasure60
variable {q : ℕ}

/-- The inverse square of any constant times the squared lattice norm is summable
on an injectively indexed subfamily. -/
private lemma summable_minor {ι : Type} {u : ι → Fin 2 → ℤ} (hu : Function.Injective u)
    (C : ℝ) : Summable (fun i ↦ (C * ‖u i‖ ^ 2)⁻¹ ^ 2) := by
  have hs := (EisensteinSeries.summable_one_div_norm_rpow
    (show 2 < (4 : ℝ) by norm_num)).comp_injective hu
  refine (hs.mul_left (C⁻¹ ^ 2)).congr fun i ↦ ?_
  change C⁻¹ ^ 2 * ‖u i‖ ^ (-(4 : ℝ)) = (C * ‖u i‖ ^ 2)⁻¹ ^ 2
  rw [show (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
    Real.rpow_natCast, pow_mul, mul_inv, mul_pow]
  simp only [inv_pow]

/-- A compact image fits in a vertical strip and also has bounded height.
No nonemptiness of the parameter space or of the residue fibre is required. -/
theorem minor (r : Res q) {X : Type} [TopologicalSpace X] [CompactSpace X]
    (z : X → ℍ) (hz : Continuous z) :
    ∃ μ : Rows r → ℝ, (∀ v, 0 < μ v) ∧ Summable (fun v ↦ (μ v)⁻¹ ^ 2) ∧
      ∀ x v, μ v ≤ lam r (z x) v := by
  obtain ⟨A, B, hB, hstrip⟩ := UpperHalfPlane.subset_verticalStrip_of_isCompact
    (isCompact_range hz)
  obtain ⟨D, hD⟩ := (isCompact_range (UpperHalfPlane.continuous_im.comp hz)).bddAbove
  let M := max 1 D
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hheight (x : X) : (z x).im ≤ M :=
    le_trans (hD (Set.mem_range_self x)) (le_max_right _ _)
  let w : ℍ := ⟨⟨A, B⟩, hB⟩
  let C : ℝ := EisensteinSeries.r w ^ 2 / M
  have hw := EisensteinSeries.r_pos w
  have hC : 0 < C := div_pos (pow_pos hw _) hM
  let u : Rows r → Fin 2 → ℤ := fun v ↦ (finTwoArrowEquiv ℤ).symm v.val.val
  have hu : Function.Injective u := fun _ _ h ↦
    Subtype.ext (Subtype.ext ((finTwoArrowEquiv ℤ).symm.injective h))
  have hne (v : Rows r) : u v ≠ 0 := fun h ↦
    v.val.property (Prod.ext (congrFun h 0) (congrFun h 1))
  refine ⟨fun v ↦ C * ‖u v‖ ^ 2,
    fun v ↦ mul_pos hC (pow_pos (norm_pos_iff.mpr (hne v)) _), summable_minor hu C, ?_⟩
  intro x v
  have hr : EisensteinSeries.r w ≤ EisensteinSeries.r (z x) :=
    EisensteinSeries.r_lower_bound_on_verticalStrip (z x) hB (hstrip (Set.mem_range_self x))
  have hlin := (mul_le_mul_of_nonneg_right hr (norm_nonneg (u v))).trans
    (EisensteinSeries.r_mul_max_le (z x) (hne v))
  change (EisensteinSeries.r w ^ 2 / M) * ‖u v‖ ^ 2 ≤
    ‖(u v 0 : ℂ) * (z x : ℂ) + u v 1‖ ^ 2 / (z x).im
  rw [div_mul_eq_mul_div, ← mul_pow]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (z x).im_pos (hheight x)).trans
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hw.le (norm_nonneg _)) hlin 2) (z x).im_pos.le)

#check minor
#print axioms minor
end GoldbachBelowTwo.Hydra051.ThetaBase60
