import PrintedRoot62

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open Review207.Budget.Fold.Journal (Book)
open Review207.Scalar216 (CuspValues gap_iff_theta)
open Z216.Fold.Print.T17 (realized_at)

namespace GoldbachBelowTwo.Hydra051.KSReal58

/-- One actual basis per positive level suffices. Only exceptional rows of that
basis are tested; the given cusp form need not be one of its basis vectors. -/
theorem of_book_rows62
    (books : ∀ q : ℕ, 1 ≤ q → ∃ B : Book, B.BasisAt q ∧
      ∀ i : ℕ, B.ev i < 1/4 → Real.sqrt (1/4 - B.ev i) ≤ 7/64) : RealGap := by
  intro q hq κ f hf hn a ha hlt he
  obtain ⟨B, hb, rows⟩ := books q hq
  have hx : a ∈ CuspValues q := ⟨ha, κ, f, hf, hn, he⟩
  obtain ⟨i, rfl⟩ := realized_at hb hx
  exact gap_iff_theta.mpr (rows i hlt)

#check of_book_rows62
#print axioms of_book_rows62

end GoldbachBelowTwo.Hydra051.KSReal58
