import PrintedRoot62

/-! Invariance of the full holomorphic term under a change of Petersson frame. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal.Book
open Audit236 Z216.Fold.Print.T17

namespace GoldbachBelowTwo.Hydra051.SwapH62

/-- The mixed block is invariant at each weight. The Maaß data do not enter
`hBook`, and congruence of the outer sum needs no summability hypothesis. -/
theorem total {q h n : ℕ} {K L : HolData} (hq : 0 < q)
    (pK : Petersson (areaAt q) q K) (pL : Petersson (areaAt q) q L)
    (F G : Maa) (hh : 0 < h) (hn : 0 < n) (b : Bool) (f : ℝ → ℂ) :
    (if b then (0 : ℂ) else ∑' k : Weights b, ∑ i, hBook (table F K) q h n f k.val i) =
    (if b then (0 : ℂ) else ∑' k : Weights b, ∑ i, hBook (table G L) q h n f k.val i) := by
  cases b with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine tsum_congr fun k => ?_
    exact pK.block pL hq F k hh hn f

end GoldbachBelowTwo.Hydra051.SwapH62
