import HydraFixed051
/-! A gap on any one Petersson ONB at the level of the existing trace.
The trace supplies only qualitative spectral information, never a gap.
We keep the two analytic obligations explicit for use without the trace. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Audit236
namespace GoldbachBelowTwo.Hydra051
variable {q : ℕ} {D : Family}

/-- The gap reads neither Fourier coefficients nor holomorphic rows. -/
def gapBook (D : Family) : Book where
  ev := D.ev
  form := D.form
  rho := fun _ _ _ => 0
  dim := fun _ => 0
  psi := fun _ _ _ _ => 0

/-- From a reference basis at this level, with no numerical hypothesis. -/
theorem gap_support_of_basis {C : Book} (base : C.BasisAt q) :
    LowFinite q ∧ CrossOrthogonal q := by
  constructor
  · intro L
    refine ⟨C.form '' {i | C.ev i ≤ L}, (base.discrete L).image C.form, ?_⟩
    intro a ha hL f hf
    apply Submodule.span_mono (R := ℂ) _ (base.span a ha f hf)
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact ⟨i, hi.le.trans hL, rfl⟩
  · intro R hr a b ha hb hne u v hu hv
    exact base.canonical.orthogonal_pair hr ha hb hu hv hne

/-- The new book retains the given labels, eigenvalues and pointwise forms. -/
theorem gapBook_basis (h : PeterssonONB q D) (l : LowFinite q) (o : CrossOrthogonal q) :
    (gapBook D).BasisAt q := by
  have d : (gapBook D).Discrete := onb_finite h l
  apply basis_of_onb _ d _ o
  refine ⟨h.pos, ?_, h.cusp, h.realization⟩
  intro i
  simp only [fullList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- Exact residual obligation if no reference basis is available. -/
theorem gap_iff_of_onb (h : PeterssonONB q D) (hfloor : ∀ i, 975/4096 ≤ D.ev i) :
    (∃ B : Book, B.BasisAt q ∧ Bound150 B) ↔ LowFinite q ∧ CrossOrthogonal q := by
  constructor
  · rintro ⟨B, hb, _⟩
    exact gap_support_of_basis hb
  · rintro ⟨l, o⟩
    exact ⟨gapBook D, gapBook_basis h l o, bound150_floor.mpr hfloor⟩

/-- No matching of labels with the trace book, nor a gap on that book. -/
theorem Kuznetsov151.gap_of_onb (tr : Kuznetsov151) (hq : 1 ≤ q)
    (h : PeterssonONB q D) (hfloor : ∀ i, 975/4096 ≤ D.ev i) :
    ∃ B : Book, B.BasisAt q ∧ Bound150 B :=
  (gap_iff_of_onb h hfloor).mpr (gap_support_of_basis (tr.basis hq))

/-- Reuse the very same existential Maaß input and its chosen ONB. The extra
row condition P can be arbitrary; in particular no Hecke estimate is used. -/
theorem Kuznetsov151.gap_of_chosen (tr : Kuznetsov151) {P : ℕ → Family → Prop}
    (ma : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧ P q D)
    (hfloor : ∀ q : ℕ, ∀ hq : 1 ≤ q, ∀ i, 975/4096 ≤ (ma q hq).choose.ev i) :
    ∀ q : ℕ, 1 ≤ q → ∃ B : Book, B.BasisAt q ∧ Bound150 B :=
  fun q hq => tr.gap_of_onb hq (ma q hq).choose_spec.1 (hfloor q hq)

#check @Kuznetsov151.gap_of_onb
#check @Kuznetsov151.gap_of_chosen
#print axioms gap_iff_of_onb
#print axioms Kuznetsov151.gap_of_onb
#print axioms Kuznetsov151.gap_of_chosen
end GoldbachBelowTwo.Hydra051
