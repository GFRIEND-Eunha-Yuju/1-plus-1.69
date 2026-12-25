import EndJournal38

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open scoped UpperHalfPlane
open GoldbachBelowTwo.V7Port.Spectral Review208

namespace GoldbachBelowTwo.Hydra051.Bridge39

/-- The column at frequency one already supplies a continuation for every seed.
No diagonal bound or identification between different frequencies is needed. -/
theorem cont_of_bm {C e : ℝ}
    (h : ∀ q : ℕ, 0 < q → ∀ n : ℕ, 0 < n → Review200.PrintedRaw.BMAt C e q n) :
    ∀ q : ℕ, 0 < q → ∀ S : Review205.Seeds q, ∀ p : ℍ,
      ∃ g, ExtendsHalf (Review205.heightSeries S.val p) g := by
  intro q hq S p
  obtain ⟨ι, _, J, u, hcol, _⟩ := h q hq 1 one_pos
  obtain ⟨i, rfl⟩ := J.surjective S
  obtain ⟨E, hE, _⟩ := hcol i
  exact ⟨E p, hE.extendsHalf p⟩

#print axioms cont_of_bm
end GoldbachBelowTwo.Hydra051.Bridge39
