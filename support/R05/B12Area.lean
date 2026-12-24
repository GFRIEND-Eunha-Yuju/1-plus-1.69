import Page151
import B12Audit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
namespace B12
open GoldbachBelowTwo.Hydra051
variable {q : ℕ} {B : Book}

/-- No choice of L² embedding. Only test Parseval on single eigenfunctions. -/
theorem basis_iff_area (hq : 1 ≤ q) :
    B.BasisAt q ↔
    Tendsto B.ev atTop atTop ∧
    (∀ i, 0 < B.ev i) ∧
    (∀ i, IsMaassCuspForm q (spec (B.ev i)) (B.form i)) ∧
    (∀ i j, (∫ z, B.form i z * conj (B.form j z) ∂areaAt q) = if i = j then 1 else 0) ∧
    ∀ a : ℝ, 0 < a → ∀ u, IsMaassCuspForm q (spec a) u →
      (∀ i, B.ev i ≠ a → (∫ z, u z * conj (B.form i z) ∂areaAt q) = 0) ∧
      HasSum (fun i => (∫ z, u z * conj (B.form i z) ∂areaAt q) *
        (∫ z, B.form i z * conj (u z) ∂areaAt q)) (∫ z, u z * conj (u z) ∂areaAt q) := by
  have hr := repsAt_ok hq
  constructor
  · intro h
    refine ⟨discrete_iff_escape.mp h.discrete, h.pos, h.cusp, row_area hq h, ?_⟩
    intro a ha u hu
    constructor
    · intro i ne
      rw [← PairArea58.pair hq (nice hu) (nice (h.cusp i))]
      exact h.canonical.orthogonal_pair hr ha (h.pos i) hu (h.cusp i) ne
    · have e : HasSum (fun i => Review207.Budget.Fold.Journal.pairing (repsAt q) u (B.form i) *
        Review207.Budget.Fold.Journal.pairing (repsAt q) (B.form i) u)
        (Review207.Budget.Fold.Journal.pairing (repsAt q) u u) :=
          (h.canonical.full_onb h.full).energy hr ha hu
      simp_rw [PairArea58.pair hq (nice hu) (nice hu),
        fun i => PairArea58.pair hq (nice hu) (nice (h.cusp i)),
        fun i => PairArea58.pair hq (nice (h.cusp i)) (nice hu)] at e
      exact e
  · rintro ⟨esc, pos, cusp, gram, data⟩
    have d := discrete_iff_escape.mpr esc
    have g (i j : ℕ) : Review207.Budget.Fold.Journal.pairing (repsAt q) (B.form i) (B.form j) =
        if i = j then 1 else 0 :=
      (PairArea58.pair hq (nice (cusp i)) (nice (cusp j))).trans (gram i j)
    refine ⟨d, pos, cusp, ⟨repsAt q, hr, g⟩, ?_⟩
    intro a ha u hu
    obtain ⟨off, en⟩ := data a ha u hu
    let J := (fibre_finite d a).toFinset
    have hj : ∀ i, i ∈ J ↔ B.ev i = a := by
      intro i; unfold J; rw [Set.Finite.mem_toFinset]; rfl
    have energy : Review207.Budget.Fold.Journal.pairing (repsAt q) u u = ∑ i ∈ J,
        Review207.Budget.Fold.Journal.pairing (repsAt q) u (B.form i) *
        Review207.Budget.Fold.Journal.pairing (repsAt q) (B.form i) u := by
      simp_rw [PairArea58.pair hq (nice hu) (nice hu),
        fun i => PairArea58.pair hq (nice hu) (nice (cusp i)),
        fun i => PairArea58.pair hq (nice (cusp i)) (nice hu)]
      refine en.tsum_eq.symm.trans (tsum_eq_sum ?_)
      exact fun i hi => mul_eq_zero_of_left (off i (mt (hj i).mpr hi)) _
    have he : u = ∑ i ∈ J, Review207.Budget.Fold.Journal.pairing (repsAt q) u (B.form i) • B.form i := by
      funext x
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact project_of_energy (F:=B.form) hr (nice hu) hu.invariant (fun i => nice (cusp i))
        (fun i => (cusp i).invariant) J (fun i _ j _ => g i j) energy x
    rw [he]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨i,(hj i).mp hi⟩,rfl⟩

#print axioms basis_iff_area
#print axioms period_zero_iff
set_option pp.explicit true in
#print IsHoloCuspForm
set_option pp.funBinderTypes true in
#print PeterssonONB
end B12
end GoldbachBelowTwo.Hydra051.Independent
