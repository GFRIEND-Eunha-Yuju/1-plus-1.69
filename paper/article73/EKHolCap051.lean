import Kernel236

/-! Transfer the T17 holomorphic cutoff using only the two-chart mixed sums.
The two books may have unrelated Maaß data and different row index types. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open scoped ComplexConjugate
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal.Book
open Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock

variable {H K : HolData} {z h n : ℕ}

/-- A common raw mixed sum at each even weight suffices for every strict cutoff. -/
theorem hol_cap (U V : Maa)
    (hmix : ∀ k : Weights false,
      crossH (table U H) z h n k.val = crossH (table V K) z h n k.val)
    (f : ℝ → ℂ) (j : ℕ) :
    (∑ k ∈ below false j, ∑ i, hBook (table U H) z h n f k.val i) =
      ∑ k ∈ below false j, ∑ i, hBook (table V K) z h n f k.val i := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h_factor, h_factor, hmix k]

/-- The same input written directly with the normalized coefficients of `q_series`. -/
theorem hol_cap_of_psiQ (U V : Maa)
    (hmix : ∀ k : Weights false,
      (∑ i : Fin (H.dim k.val), conj (psiQ k.val (H.form k.val i) 1 h) *
        psiQ k.val (H.form k.val i) (sigmaCusp z 1) n) =
      ∑ i : Fin (K.dim k.val), conj (psiQ k.val (K.form k.val i) 1 h) *
        psiQ k.val (K.form k.val i) (sigmaCusp z 1) n)
    (f : ℝ → ℂ) (j : ℕ) :
    (∑ k ∈ below false j, ∑ i, hBook (table U H) z h n f k.val i) =
      ∑ k ∈ below false j, ∑ i, hBook (table V K) z h n f k.val i :=
  hol_cap (H := H) (K := K) (z := z) (h := h) (n := n) U V hmix f j

/-- The exact conditional term of `JointDiscrete`; the opposite sign needs no input. -/
theorem hol_cap_if (U V : Maa) (b : Bool)
    (hmix : b = false → ∀ k : Weights false,
      crossH (table U H) z h n k.val = crossH (table V K) z h n k.val)
    (f : ℝ → ℂ) (j : ℕ) :
    (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table U H) z h n f k.val i) =
      (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table V K) z h n f k.val i) := by
  cases b with
  | false => exact hol_cap U V (hmix rfl) f j
  | true => rfl

end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
