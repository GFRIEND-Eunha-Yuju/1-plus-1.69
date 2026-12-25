import EKSine051
/-! Remove a compact cut in both parts of a difference of spectral traces.
No uniform convergence on the open complementary segment, separate vanishing
of the two spectra, or summability of the unweighted coefficients is assumed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace GoldbachBelowTwo.Hydra051.EKUnique
open MeasureTheory Set Filter Topology EKLaplace

def strip (t : ℂ) : Prop := 2 * |t.im| < 1 ∧ (t^2).im = 0

def wt (t : ℂ) : ℂ := if t = 0 then 1 else Real.pi * t / Complex.sinh (Real.pi * t)

def major (t : ℂ) : ℝ := ‖wt t‖ + ((1 + |t.re|)^3)⁻¹

theorem wt_measurable : Measurable wt := by
  unfold wt
  exact Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const
    (by fun_prop)

theorem wt_ne {t : ℝ} (ht : 0 < t) : wt t ≠ 0 := by
  have hp := mul_pos Real.pi_pos ht
  rw [wt, ite_eq_right (Complex.ofReal_ne_zero.mpr ht.ne'), ← Complex.ofReal_mul,
    ← Complex.ofReal_sinh]
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')
    (Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hp).ne')

theorem strip_real (t : ℝ) : strip t := by simp [strip, ← Complex.ofReal_pow]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {a : α → ℂ} {τ : α → ℂ}

theorem wt_int (hτ : Measurable τ) (ha : AEStronglyMeasurable a μ)
    (hi : Integrable (fun y => major (τ y) * ‖a y‖) μ) :
    Integrable (fun y => wt (τ y) * a y) μ := by
  refine hi.mono' ((wt_measurable.comp hτ).aestronglyMeasurable.mul ha) ?_
  refine Eventually.of_forall fun y => ?_
  rw [norm_mul,major]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)

/-- The compact kernels can depend on b. The *same* kernel sequence must be
used on both parts of the trace. The bound is uniform only in the cut. -/
theorem cut_lim (ha : AEStronglyMeasurable a μ)
    (hi : Integrable (fun y => major (τ y) * ‖a y‖) μ)
    (hτ : ∀ᵐ y ∂μ, strip (τ y)) {X : ℕ → ℂ → ℂ} {C b : ℝ}
    (hm : ∀ k, AEStronglyMeasurable (fun y => X k (τ y)) μ)
    (hd : ∀ k t, strip t → ‖X k t‖ ≤ C * major t)
    (hl : ∀ t, strip t → Tendsto (fun k => X k t) atTop (𝓝 (S t b * wt t))) :
    Tendsto (fun k => ∫ y, X k (τ y) * a y ∂μ) atTop
      (𝓝 (∫ y, S (τ y) b * (wt (τ y) * a y) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun y => C * (major (τ y) * ‖a y‖))
    (fun k => (hm k).mul ha) (hi.const_mul C) ?_ ?_
  · intro k
    filter_upwards [hτ] with y hy
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hd k _ hy) (norm_nonneg _)
  · filter_upwards [hτ] with y hy
    rw [← mul_assoc]
    exact (hl _ hy).mul_const _

variable {δ : Type*} {ok : δ → Prop} {H : δ → ℂ → ℂ}

/-- A kernel approximation statement only; independent of all spectral tables.
The scale (sinh b)/8 can be incorporated in H by scaling the test function. -/
def approx (ok : δ → Prop) (H : δ → ℂ → ℂ) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ (u : ℕ → δ) (C : ℝ), (∀ k, ok (u k)) ∧
    (∀ k t, strip t → ‖H (u k) t‖ ≤ C * major t) ∧
    ∀ t, strip t → Tendsto (fun k => H (u k) t) atTop (𝓝 (S t b * wt t))

/-- A countable discrete table (zero padding allowed) cannot cancel an
absolutely continuous density against all compact transforms. -/
theorem of_compact (ap : approx ok H)
    (hm : ∀ u, ok u → Measurable (fun t : ℝ => H u t))
    {v d : ℕ → ℂ} (hv : ∀ i, strip (v i))
    (hd : Integrable (fun i => major (v i) * ‖d i‖) Measure.count)
    {g : ℝ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hi : IntegrableOn (fun t : ℝ => major t * ‖g t‖) (Ioi 0))
    (he : ∀ u, ok u → (∫ i, H u (v i) * d i ∂Measure.count) +
      (∫ t : ℝ in Ioi 0, H u t * g t) = 0) : ∀ᵐ t : ℝ, 0 < t → g t = 0 := by
  have mv : Measurable v := measurable_of_countable _
  have md : Measurable d := measurable_of_countable _
  have hw := wt_int mv md.aestronglyMeasurable hd
  have hr := wt_int Complex.continuous_ofReal.measurable hg hi
  have hE : ∀ᵐ i ∂Measure.count, onCross (v i) :=
    Eventually.of_forall fun i => ⟨(hv i).1.le,(hv i).2⟩
  have h : ∀ᵐ t : ℝ, 0 < t → wt t * g t = 0 := by
    refine sine_mixed hw mv (countable_range _) hE hr ?_
    intro b hb
    obtain ⟨u,C,hu,bd,lim⟩ := ap b hb
    have ld := cut_lim md.aestronglyMeasurable hd (Eventually.of_forall hv)
      (fun k => (measurable_of_countable _).aestronglyMeasurable) bd lim
    have lr := cut_lim hg hi (Eventually.of_forall strip_real)
      (fun k => (hm _ (hu k)).aestronglyMeasurable) bd lim
    refine tendsto_nhds_unique (ld.add lr) ?_
    simp only [he _ (hu _)]
    exact tendsto_const_nhds
  filter_upwards [h] with t ht hp
  exact (mul_eq_zero.mp (ht hp)).resolve_left (wt_ne hp)
end GoldbachBelowTwo.Hydra051.EKUnique
