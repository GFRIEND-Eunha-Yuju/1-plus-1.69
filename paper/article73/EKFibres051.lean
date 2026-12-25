import EKUnique051
/-! A uniqueness result directly on the *unfolded* space. Repeated eigenvalues
and paired signs need not be injectively parameterized. Only the total on a
Borel preimage is asserted to vanish. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace GoldbachBelowTwo.Hydra051.EKUnique
open MeasureTheory Filter Topology Set
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → ℝ} {f : α → ℂ}

theorem fibres (hf : Integrable f μ) (hX : Measurable X)
    (hI : ∀ᵐ x ∂μ, X x ∈ Icc (0 : ℝ) 1) {z : ℕ → ℝ}
    (hz : ∀ j, 0 < z j) (hz0 : Tendsto z atTop (𝓝 0))
    (he : ∀ j, (∫ x, (1 / (1 + z j * X x)) • f x ∂μ) = 0)
    {B : Set ℝ} (hB : MeasurableSet B) : (∫ x in X ⁻¹' B, f x ∂μ) = 0 := by
  have hm := moments hf hX hI hz hz0 he
  have ht : (∫ x, f x ∂μ) = 0 := by simpa using hm 0
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ => (∫ x in X ⁻¹' S, f x ∂μ) = 0)
    ((borel_eq_generateFrom_isClosed (α := ℝ))) isPiSystem_isClosed ?_ ?_ ?_ ?_ B hB
  · simp
  · intro S hS
    change IsClosed S at hS
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    let g (n : ℕ) (t : ℝ) := (1 + (n : ℝ) * Metric.infDist t S)⁻¹
    have hd (n : ℕ) (t : ℝ) : 1 ≤ 1 + (n : ℝ) * Metric.infDist t S :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)
    have hg (n : ℕ) : Continuous (g n) :=
      (continuous_const.add (continuous_const.mul (Metric.continuous_infDist_pt S))).inv₀
        (fun t => (lt_of_lt_of_le zero_lt_one (hd n t)).ne')
    let F (n : ℕ) (x : α) := g n (X x) • f x
    have hF (n : ℕ) : (∫ x, F n x ∂μ) = 0 :=
      continuous_tests hf hX hI hm (hg n).continuousOn
    have hl : Tendsto (fun n => ∫ x, F n x ∂μ) atTop
        (𝓝 (∫ x, (X ⁻¹' S).indicator f x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
        (fun n => ((hg n).measurable.comp hX).aestronglyMeasurable.smul hf.aestronglyMeasurable)
        hf.norm ?_ ?_
      · intro n
        refine Eventually.of_forall fun x => ?_
        have h1 := hd n (X x)
        have hb : ‖g n (X x)‖ ≤ 1 := by
          unfold g
          rw [Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h1))]
          exact inv_le_one_of_one_le₀ h1
        rw [show F n x = g n (X x) • f x from rfl, norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) hb
      · refine Eventually.of_forall fun x => ?_
        by_cases hx : X x ∈ S
        · simp [F, g, Metric.infDist_zero_of_mem hx, hx]
        · have hp := (hS.notMem_iff_infDist_pos hs).mp hx
          have hg0 : Tendsto (fun n : ℕ => g n (X x)) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1:ℝ))).add_atTop
              (tendsto_natCast_atTop_atTop.atTop_mul_const hp))
          simpa [F,hx] using hg0.smul (tendsto_const_nhds (x := f x))
    rw [integral_indicator (hX hS.measurableSet)] at hl
    exact tendsto_nhds_unique hl (by simp only [hF]; exact tendsto_const_nhds)
  · intro S hs ih
    rw [preimage_compl, setIntegral_compl (hX hs) hf, ht, ih, sub_zero]
  · intro S hd hs ih
    have hd' : Pairwise (Function.onFun Disjoint (fun j => X ⁻¹' S j)) :=
      fun _ _ hij => (hd hij).preimage _
    rw [preimage_iUnion, integral_iUnion (fun j => hX (hs j)) hd' hf.integrableOn]
    simp only [ih,tsum_zero]

/-- Only injectivity off a null set is needed for a pointwise conclusion.
    This permits a discrete component within the continuous spectrum. -/
theorem recover_on {β : Type*} [MeasurableSpace β] {ν : Measure β} {g : β → ℂ}
    (hg : Integrable g ν) (hf : Integrable f μ) (hX : Measurable X)
    (hI : ∀ᵐ x ∂μ, X x ∈ Icc (0 : ℝ) 1) {z : ℕ → ℝ}
    (hz : ∀ j, 0 < z j) (hz0 : Tendsto z atTop (𝓝 0))
    (he : ∀ j, (∫ x, (1 / (1 + z j * X x)) • f x ∂μ) = 0)
    (read : ∀ s : Set β, MeasurableSet s → ∃ B : Set ℝ, MeasurableSet B ∧
      (∫ t in s, g t ∂ν) = ∫ x in X ⁻¹' B, f x ∂μ) : ∀ᵐ t ∂ν, g t = 0 := by
  apply hg.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro s hs _
  obtain ⟨B,hB,hread⟩ := read s hs
  exact hread.trans (fibres hf hX hI hz hz0 he hB)
end GoldbachBelowTwo.Hydra051.EKUnique
