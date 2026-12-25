import EKDiagonal051
/-! Use the published traces only through their finite-window limits.
No unrestricted integral is subtracted before its integrability is proved. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 150000
noncomputable section
namespace GoldbachBelowTwo.Hydra051.FoldPairs
open MeasureTheory Set Filter Topology EKUnique
open scoped ComplexConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {τ f : α → ℂ}

def cutTest (u : ℝ → ℂ) : Prop := test u ∧ ∃ C : ℝ, ∀ t, strip t → ‖negK u t‖ ≤ C * major t

theorem cutTest.approx (ap : approx test negK) : EKUnique.approx cutTest negK := by
  intro b hb
  obtain ⟨u,C,hu,hb',hl⟩ := ap b hb
  exact ⟨u,C,fun k => ⟨hu k,C,hb' k⟩,hb',hl⟩

theorem cutTest.integrable {u : ℝ → ℂ} (hu : cutTest u)
    (ht : ∀ y, strip (τ y)) (hm : AEStronglyMeasurable (fun y => negK u (τ y)) μ)
    (hf : AEStronglyMeasurable f μ) (hi : Integrable (fun y => major (τ y) * ‖f y‖) μ) :
    Integrable (fun y => negK u (τ y) * f y) μ := by
  obtain ⟨C,hC⟩ := hu.2
  refine (hi.const_mul C).mono' (hm.mul hf) (Eventually.of_forall fun y => ?_)
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC _ (ht y)) (norm_nonneg _)

theorem lim_boxes (hm : Measurable τ) (hf : Integrable f μ) :
    Tendsto (fun j : ℕ => ∫ y in box τ (j:ℝ), f y ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) := by
  let s : ℕ → Set α := fun j => box τ j
  have me : ∀ j, MeasurableSet (s j) := by
    intro j; unfold s box
    exact measurableSet_le (by fun_prop) measurable_const
  have mono : Monotone s := by
    intro i j h y hy
    change 1 + |(τ y).re| ≤ (i:ℝ) at hy
    change 1 + |(τ y).re| ≤ (j:ℝ)
    exact hy.trans (Nat.cast_le.mpr h)
  have all : (⋃ j, s j) = univ := eq_univ_of_forall fun y =>
    mem_iUnion.mpr ⟨_,(exists_nat_gt (1+|(τ y).re|)).choose_spec.le⟩
  have hi : IntegrableOn f (⋃ j, s j) μ := hf.integrableOn
  have e := tendsto_setIntegral_of_monotone me mono hi
  rw [all, setIntegral_univ] at e
  exact e

abbrev plusMeasure : Measure ℝ := volume.restrict (Ioi 0)

def truncTrace (v a : ℕ → ℂ) (A : ℝ → ℂ) (u : ℝ → ℂ) (j : ℕ) : ℂ :=
  (∫ i in box v j, negK u (v i) * a i ∂Measure.count) +
    (1/(4*Real.pi):ℂ) * ∫ t in box Complex.ofReal j, negK u t * A t ∂plusMeasure

theorem truncTrace_lim {v a : ℕ → ℂ} {A : ℝ → ℂ} {u : ℝ → ℂ} (h : absAt v a A u) :
    Tendsto (truncTrace v a A u) atTop (𝓝 (traceAt v a A u)) := by
  exact (lim_boxes (measurable_of_countable v) h.1).add
    ((lim_boxes Complex.continuous_ofReal.measurable h.2).const_mul _)

/-- The two columns are allowed a different finite index set for each source.
This is a quadratic diagonal estimate on each column, not on its transform. -/
def colWindows (μ : Measure α) (τ f : α → ℂ) : Prop :=
  AEStronglyMeasurable f μ ∧ ∃ (m : ℕ) (L R : α → Fin m → ℂ),
    diagonal μ τ L ∧ diagonal μ τ R ∧ ∀ᵐ y ∂μ, f y = ∑ i, conj (L y i) * R y i

theorem colWindows.mass (h : colWindows μ τ f) : windowMass μ τ f := by
  obtain ⟨hm,m,L,R,hl,hr,e⟩ := h
  exact hl.cross hr hm e

/-- One common exhaustion and agreement in the limit; no full-integral
identity, absolute convergence or identifying a.e. relation is an input. -/
def windowsAgree (A B : ℝ → ℂ) : Prop :=
  ∃ v a d : ℕ → ℂ, (∀ i, strip (v i)) ∧
    colWindows Measure.count v a ∧ colWindows Measure.count v d ∧
    colWindows plusMeasure Complex.ofReal A ∧ colWindows plusMeasure Complex.ofReal B ∧
    ∀ u, test u → Tendsto (fun j => truncTrace v a A u j - truncTrace v d B u j) atTop (𝓝 0)

private theorem abs_cut {v a : ℕ → ℂ} {A : ℝ → ℂ} {u : ℝ → ℂ} (hu : cutTest u)
    (hv : ∀ i, strip (v i)) (ha : colWindows Measure.count v a)
    (hA : colWindows plusMeasure Complex.ofReal A)
    {D : ℝ} (hD : 0 < D) (bd : ∀ t, strip t → major t ≤ D * ((1+|t.re|)^3)⁻¹) :
    absAt v a A u := by
  exact ⟨hu.integrable hv (measurable_of_countable _).aestronglyMeasurable ha.1
      (ha.mass.integrable_major_of_bound (measurable_of_countable v) hv hD bd),
    hu.integrable strip_real (negK_meas hu.1).aestronglyMeasurable hA.1
      (hA.mass.integrable_major_of_bound Complex.continuous_ofReal.measurable strip_real hD bd)⟩

theorem windowsAgree.eq_of_decay {A B : ℝ → ℂ} (ap : approx test negK) (c : windowsAgree A B)
    {D : ℝ} (hD : 0 < D) (bd : ∀ t, strip t → major t ≤ D * ((1+|t.re|)^3)⁻¹) :
    ∀ᵐ t : ℝ, 0 < t → A t = B t := by
  obtain ⟨v,a,d,hv,ha,hd,hA,hB,eq⟩ := c
  let p : ℂ := 1/(4*Real.pi)
  have hp : p ≠ 0 := by unfold p; exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  have hi := (hA.mass.sub hB.mass).integrable_major_of_bound
    Complex.continuous_ofReal.measurable strip_real hD bd
  have hc : IntegrableOn (fun t : ℝ => major t * ‖p * (A t - B t)‖) (Ioi 0) := by
    simp_rw [norm_mul,mul_left_comm (major _) ‖p‖]
    exact hi.const_mul _
  have h : ∀ᵐ t : ℝ, 0 < t → p * (A t - B t) = 0 := by
    refine of_compact (cutTest.approx ap) (fun _ hu => negK_meas hu.1) hv
      (d:=fun i => a i - d i) ((ha.mass.sub hd.mass).integrable_major_of_bound
        (measurable_of_countable v) hv hD bd)
      (g:=fun t => p * (A t - B t)) ((hA.1.sub hB.1).const_mul p) hc ?_
    intro u hu
    have i1 := abs_cut hu hv ha hA hD bd
    have i2 := abs_cut hu hv hd hB hD bd
    have ht := tendsto_nhds_unique ((truncTrace_lim i1).sub (truncTrace_lim i2)) (eq u hu.1)
    simp_rw [mul_left_comm (negK u _) p]
    rw [integral_const_mul]
    simp_rw [mul_sub (negK u _)]
    rw [integral_sub i1.1 i2.1,integral_sub i1.2 i2.2,mul_sub,sub_add_sub_comm]
    exact ht
  filter_upwards [h] with t ht hp' using sub_eq_zero.mp ((mul_eq_zero.mp (ht hp')).resolve_left hp)
end GoldbachBelowTwo.Hydra051.FoldPairs
