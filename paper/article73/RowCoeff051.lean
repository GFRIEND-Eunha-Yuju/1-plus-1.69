import T17Folio216
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
open Review207.Budget.Fold.Journal (Book)
open Review207.Budget.Fold.Print (BHM)
open Z216.Fold.Modes.Edge051 (CoeffAt)
namespace Z216.Fold.Print.T17

/-- BHM p.704 (2.7) on the actual rows, with the p.703 bounds
(2.4) for Maass and the preceding bound for holomorphic rows. -/
structure RowCoeff (B : Book) (z : ℕ) : Prop where
  maass : ∀ i, ∃ a, BHM z a (mRow B i) ∧
    ∀ n : ℕ, 0 < n → n.Coprime z → ‖a n‖ ≤ MR n
  holo : ∀ k : ℕ, Even k → 2 ≤ k → ∀ j : Fin (B.dim k),
    ∃ a, BHM z a (hRow B k j) ∧ ∀ n : ℕ, 0 < n → n.Coprime z → ‖a n‖ ≤ HR n

theorem row_coeff {B : Book} {z : ℕ} (h : RowCoeff B z) : CoeffAt B z := by
  constructor
  · intro i
    obtain ⟨a, he, hd⟩ := h.maass i
    exact ⟨a, mRow B i, he, hd, fun _ _ => rfl⟩
  · intro k hk h2 j
    obtain ⟨a, he, hd⟩ := h.holo k hk h2 j
    exact ⟨a, hRow B k j, he, hd, fun _ _ => rfl⟩

#print axioms row_coeff
end Z216.Fold.Print.T17
