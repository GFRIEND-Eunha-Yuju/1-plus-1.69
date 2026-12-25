import EKFibres051
/-! Recover the continuous part of a mixed transform *without* identifying
    individual atomic rows, and without first constructing a Radon-Nikodym
    density on the common resolvent coordinate. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace GoldbachBelowTwo.Hydra051.EKUnique
open Set Filter MeasureTheory Topology
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

theorem leftEmbedding : MeasurableEmbedding (@Sum.inl α β) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ h => h.inl_image⟩
theorem rightEmbedding : MeasurableEmbedding (@Sum.inr α β) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ h => h.inr_image⟩

def mix (μ : Measure α) (ν : Measure β) : Measure (α ⊕ β) :=
  μ.map Sum.inl + ν.map Sum.inr

theorem mix_ae {P : α ⊕ β → Prop} :
    (∀ᵐ x ∂mix μ ν, P x) ↔ (∀ᵐ a ∂μ, P (Sum.inl a)) ∧ (∀ᵐ b ∂ν, P (Sum.inr b)) := by
  rw [mix, ae_add_measure_iff, leftEmbedding.ae_map_iff, rightEmbedding.ae_map_iff]

theorem mix_int {F : α ⊕ β → ℂ} (ha : Integrable (fun a => F (.inl a)) μ)
    (hb : Integrable (fun b => F (.inr b)) ν) : Integrable F (mix μ ν) :=
  (leftEmbedding.integrable_map_iff.mpr ha).add_measure (rightEmbedding.integrable_map_iff.mpr hb)

theorem mix_eq {F : α ⊕ β → ℂ} (ha : Integrable (fun a => F (.inl a)) μ)
    (hb : Integrable (fun b => F (.inr b)) ν) :
    (∫ x, F x ∂mix μ ν) = (∫ a, F (.inl a) ∂μ) + ∫ b, F (.inr b) ∂ν := by
  rw [mix, integral_add_measure (leftEmbedding.integrable_map_iff.mpr ha)
    (rightEmbedding.integrable_map_iff.mpr hb), leftEmbedding.integral_map, rightEmbedding.integral_map]

theorem mix_set {F : α ⊕ β → ℂ} (ha : Integrable (fun a => F (.inl a)) μ)
    (hb : Integrable (fun b => F (.inr b)) ν) (s : Set (α ⊕ β)) :
    (∫ x in s, F x ∂mix μ ν) = (∫ a in Sum.inl ⁻¹' s, F (.inl a) ∂μ) +
      ∫ b in Sum.inr ⁻¹' s, F (.inr b) ∂ν := by
  have ha' : Integrable F (μ.map Sum.inl) := leftEmbedding.integrable_map_iff.mpr ha
  have hb' : Integrable F (ν.map Sum.inr) := rightEmbedding.integrable_map_iff.mpr hb
  rw [mix, Measure.restrict_add, integral_add_measure ha'.integrableOn hb'.integrableOn,
    leftEmbedding.setIntegral_map, rightEmbedding.setIntegral_map]

variable {A : α → ℝ} {X : β → ℝ} {d : α → ℂ} {g : β → ℂ}

/-- The image of the first component may have multiplicities. A measurable
    left inverse on the second component lets us discard all overlaps at once. -/
theorem mixed_seq [NullSingletonClass ν]
    (hd : Integrable d μ) (hg : Integrable g ν) (hA : Measurable A) (hX : Measurable X)
    (hAc : (range A).Countable) {r : ℝ → β} (hr : Measurable r)
    (hleft : ∀ᵐ t ∂ν, r (X t) = t)
    (hIA : ∀ᵐ a ∂μ, A a ∈ Icc (0:ℝ) 1) (hIX : ∀ᵐ t ∂ν, X t ∈ Icc (0:ℝ) 1)
    {z : ℕ → ℝ} (hz : ∀ j, 0 < z j) (hz0 : Tendsto z atTop (𝓝 0))
    (he : ∀ j, (∫ x, (1 / (1 + z j * Sum.elim A X x)) • Sum.elim d g x ∂mix μ ν) = 0) :
    ∀ᵐ t ∂ν, g t = 0 := by
  have h1 : Integrable (Sum.elim d g) (mix μ ν) := mix_int hd hg
  have h2 : ∀ᵐ x ∂mix μ ν, Sum.elim A X x ∈ Icc (0:ℝ) 1 := mix_ae.mpr ⟨hIA,hIX⟩
  refine recover_on hg h1 (hA.sumElim hX) h2 hz hz0 he ?_
  intro s hs
  let B := (r ⁻¹' s) \ range A
  refine ⟨B,(hr hs).diff hAc.measurableSet,?_⟩
  have hl : Sum.inl ⁻¹' (Sum.elim A X ⁻¹' B) = ∅ := by
    ext a; simp [B]
  have hn : ∀ᵐ t ∂ν, t ∉ r '' range A := by
    rw [ae_iff]; simp only [not_not, ofPred_mem_eq]; exact (hAc.image r).measure_zero ν
  have hright : s =ᵐ[ν] Sum.inr ⁻¹' (Sum.elim A X ⁻¹' B) := by
    filter_upwards [hleft, hn] with t ht ht'
    have hx : X t ∉ range A := fun h => ht' ⟨X t,h,ht⟩
    simp [B,ht,hx]
  rw [mix_set (F := Sum.elim d g) hd hg, hl, setIntegral_empty, zero_add]
  exact setIntegral_congr_set hright

/-- Test input in the uncombined, two-term form. -/
theorem resolvent_int {u : ℝ} (hu : 0 < u) (hg : Integrable g ν) (hX : Measurable X)
    (hIX : ∀ᵐ t ∂ν, X t ∈ Icc (0:ℝ) 1) :
    Integrable (fun t => (1 / (1 + u * X t)) • g t) ν := by
  have hm : Measurable (fun t => 1 / (1 + u * X t)) :=
    measurable_const.div (measurable_const.add (measurable_const.mul hX))
  refine hg.norm.mono' (hm.aestronglyMeasurable.smul hg.aestronglyMeasurable) ?_
  filter_upwards [hIX] with t ht
  have hp : 1 ≤ 1 + u * X t := le_add_of_nonneg_right (mul_nonneg hu.le ht.1)
  rw [norm_smul, one_div, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hp))]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hp)

theorem mixed [NullSingletonClass ν]
    (hd : Integrable d μ) (hg : Integrable g ν) (hA : Measurable A) (hX : Measurable X)
    (hAc : (range A).Countable) {r : ℝ → β} (hr : Measurable r)
    (hleft : ∀ᵐ t ∂ν, r (X t) = t)
    (hIA : ∀ᵐ a ∂μ, A a ∈ Icc (0:ℝ) 1) (hIX : ∀ᵐ t ∂ν, X t ∈ Icc (0:ℝ) 1)
    (he : ∀ u : ℝ, 0 < u → u < 1 → (∫ a, (1 / (1 + u * A a)) • d a ∂μ) +
       (∫ t, (1 / (1 + u * X t)) • g t ∂ν) = 0) : ∀ᵐ t ∂ν, g t = 0 := by
  let z (j : ℕ) := (1 : ℝ) / ((j+1 : ℕ) + 1 : ℝ)
  have hz (j : ℕ) : 0 < z j := by unfold z; positivity
  have hz0 : Tendsto z atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  refine mixed_seq hd hg hA hX hAc hr hleft hIA hIX hz hz0 fun j => ?_
  rw [mix_eq (F := fun x => (1 / (1 + z j * Sum.elim A X x)) • Sum.elim d g x)
    (resolvent_int (hz j) hd hA hIA) (resolvent_int (hz j) hg hX hIX)]
  apply he _ (hz j)
  exact (div_lt_one (by positivity : (0:ℝ) < ((j+1 : ℕ) + 1 : ℝ))).mpr
    (lt_add_of_pos_left _ (by positivity))
end GoldbachBelowTwo.Hydra051.EKUnique
