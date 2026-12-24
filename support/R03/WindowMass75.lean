import TwoTables75
/-! Scalar version of the negative-frequency comparison. This is an equivalence,
not an added spectral estimate. The two tables stay fixed while j varies. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane ComplexConjugate
open MeasureTheory Set Filter Topology
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open GoldbachBelowTwo.V7Port.Spectral Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.WindowMass75
open EKUnique FoldPairs FoldPairs.EKBlock

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {τ f : α → ℂ}

/-- Integrability on the countable exhaustion already gives global a.e. strong
measurability. No assumption on the measurability of the parameter is necessary. -/
theorem ae_of_mass (h : windowMass μ τ f) : AEStronglyMeasurable f μ := by
  obtain ⟨_, _, b⟩ := h
  let s : ℕ → Set α := fun j => box τ (max 1 (j:ℝ))
  have hu : (⋃ j, s j) = univ := eq_univ_of_forall fun y => by
    obtain ⟨j,hj⟩ := exists_nat_gt (1 + |(τ y).re|)
    exact mem_iUnion.mpr ⟨j, hj.le.trans (le_max_right _ _)⟩
  have hm : AEStronglyMeasurable f (μ.restrict (⋃ j, s j)) :=
    AEStronglyMeasurable.iUnion fun j => (b _ (le_max_left 1 (j:ℝ))).1.1
  rwa [hu, Measure.restrict_univ] at hm

private def left (z : ℂ) : ℂ := Real.sqrt ‖z‖
private def right (z : ℂ) : ℂ := z / left z

private theorem polar (z : ℂ) : conj (left z) * right z = z ∧
    ‖left z‖^2 = ‖z‖ ∧ ‖right z‖^2 = ‖z‖ := by
  have hl : ‖left z‖ = Real.sqrt ‖z‖ := by
    rw [left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs := Real.sq_sqrt (norm_nonneg z)
  have hc : conj (left z) = left z := Complex.conj_ofReal _
  by_cases hz : z = 0
  · subst z; simp [right, left]
  have hp := Real.sqrt_pos.2 (norm_pos_iff.mpr hz)
  have hn : left z ≠ 0 := norm_pos_iff.mp (hl.symm ▸ hp : 0 < ‖left z‖)
  rw [hc, right, mul_div_cancel₀ _ hn, norm_div, hl,
    show ‖z‖ / Real.sqrt ‖z‖ = Real.sqrt ‖z‖ from
      (div_eq_iff hp.ne').2 (Real.mul_self_sqrt (norm_nonneg z)).symm, hs]
  exact ⟨rfl,rfl,rfl⟩

private theorem one_column (hf : windowMass μ τ f) {L : ℂ → ℂ} (hL : ∀ z, ‖L z‖^2 = ‖z‖) :
    diagonal μ τ (fun y (_ : Fin 1) => L (f y)) := by
  obtain ⟨C, hc, b⟩ := hf
  have ident : squareCol (fun y (_ : Fin 1) => L (f y)) = fun y => ‖f y‖ := by
    funext y; simp [squareCol,hL]
  refine ⟨C, hc, fun t ht => ?_⟩
  rw [ident]
  exact ⟨(b t ht).1.norm, (b t ht).2⟩

/-- Both quadratic column estimates can be witnessed by one scalar coordinate. -/
theorem col_iff : colWindows μ τ f ↔ windowMass μ τ f := by
  refine ⟨colWindows.mass, fun h => ⟨ae_of_mass h, 1,
    fun y _ => left (f y), fun y _ => right (f y),
    one_column h (fun z => (polar z).2.1), one_column h (fun z => (polar z).2.2), ?_⟩⟩
  exact Eventually.of_forall fun y => by simpa using (polar (f y)).1.symm

/-- No choice of spectral coordinates occurs in these four total variations. -/
def variation (v a d : ℕ → ℂ) (A B : ℝ → ℂ) : Prop :=
  (∀ i, strip (v i)) ∧ windowMass Measure.count v a ∧ windowMass Measure.count v d ∧
    windowMass plusMeasure Complex.ofReal A ∧ windowMass plusMeasure Complex.ofReal B

theorem table_iff (v a d : ℕ → ℂ) (A B : ℝ → ℂ) :
    tableWindows v a d A B ↔ variation v a d A B ∧
      ∀ u, test u → Tendsto (fun j => truncTrace v a A u j - truncTrace v d B u j) atTop (𝓝 0) := by
  simp only [tableWindows, variation, col_iff, and_assoc]

/-- In particular, two absolutely convergent formulae with a common value
supply the truncation limit. Equality of bare totalized integrals alone would not do. -/
theorem of_common {v a d : ℕ → ℂ} {A B : ℝ → ℂ} (mass : variation v a d A B)
    (common : ∀ u, test u → absAt v a A u ∧ absAt v d B u ∧ traceAt v a A u = traceAt v d B u) :
    tableWindows v a d A B := by
  refine (table_iff _ _ _ _ _).2 ⟨mass, fun u hu => ?_⟩
  obtain ⟨ht, hf, he⟩ := common u hu
  simpa only [he, sub_self] using (truncTrace_lim ht).sub (truncTrace_lim hf)

/-- Specialization to exactly the fixed witnesses of TwoRoot75.Trace. -/
theorem compare_iff (T F : Maa) (q h : ℕ) {m : ℕ} (U : ℝ → Fin m → ℍ → ℂ) :
    TwoTables75.Compare T F q h U ↔ ∀ j : ℕ,
      let v := params T F
      let a := weave (atom T h j) 0
      let d := weave 0 (atom F h j)
      let A := FoldPairs.product (ReadLine.column U 1 h) (ReadLine.column U 1 (Review101.idx true (j+1)))
      let B := infinityCol q h j
      variation v a d A B ∧ ∀ u, test u →
        Tendsto (fun k => truncTrace v a A u k - truncTrace v d B u k) atTop (𝓝 0) := by
  unfold TwoTables75.Compare Windows
  exact forall_congr' fun _ => table_iff _ _ _ _ _

#print axioms ae_of_mass
#print axioms col_iff
#print axioms table_iff
#print axioms of_common
#print axioms compare_iff
end GoldbachBelowTwo.Hydra051.WindowMass75
