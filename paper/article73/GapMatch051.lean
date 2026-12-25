import HydraFixed051
/-! Transfer the spectral floor by Parseval on the supplied Petersson basis.
The reference book is unchanged; no enumeration or discrete model for D is built. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped Classical
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Audit236
namespace GoldbachBelowTwo.Hydra051
variable {q : ℕ} {C : Book} {D : Family}

/-- Every reference eigenvalue occurs in D. No matching of multiplicity labels is needed. -/
theorem match_ev_of_onb (base : C.BasisAt q) (h : PeterssonONB q D) (i : ℕ) :
    ∃ j, D.ev j = C.ev i := by
  obtain ⟨R, hr, gram⟩ := base.gram
  have reps : Reps q R := hr
  have unit : pairing R (C.form i) (C.form i) = 1 := (gram i i).trans (ite_eq_left rfl)
  by_contra hn
  have hz : HasSum (fun _ : ℕ ↦ (0 : ℂ)) (pairing R (C.form i) (C.form i)) := by
    refine (h.energy reps (base.pos i) (base.cusp i)).congr_fun ?_
    intro j
    have ne : D.ev j ≠ C.ev i := fun e ↦ hn ⟨j, e⟩
    rw [base.canonical.orthogonal_pair reps (base.pos i) (h.pos j) (base.cusp i) (h.cusp j) ne,
      zero_mul]
  rw [unit] at hz
  exact one_ne_zero (hz.unique hasSum_zero)

/-- Transfer the non-strict row bound to any reference book at the same level. -/
theorem bound150_of_onb (base : C.BasisAt q) (h : PeterssonONB q D)
    (hf : ∀ j, 975/4096 ≤ D.ev j) : Bound150 C := by
  apply bound150_floor.mpr
  intro i
  obtain ⟨j, hj⟩ := match_ev_of_onb base h i
  exact (hf j).trans_eq hj

/-- The fixed trace reference itself satisfies the bound. -/
theorem Kuznetsov151.ref_bound150 (tr : Kuznetsov151) (hq : 1 ≤ q)
    (h : PeterssonONB q D) (hf : ∀ j, 975/4096 ≤ D.ev j) : Bound150 (tr.refBook hq) :=
  bound150_of_onb (tr.basis hq) h hf

/-- Compatibility with the existential input: use the existing trace reference as witness. -/
theorem Kuznetsov151.gap_of_onb_match (tr : Kuznetsov151) (hq : 1 ≤ q)
    (h : PeterssonONB q D) (hf : ∀ j, 975/4096 ≤ D.ev j) :
    ∃ B : Book, B.BasisAt q ∧ Bound150 B :=
  ⟨tr.refBook hq, tr.basis hq, tr.ref_bound150 hq h hf⟩

end GoldbachBelowTwo.Hydra051
