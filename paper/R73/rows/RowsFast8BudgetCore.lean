import GoldbachBelowTwo.Certificates.Rows170GFallback
import GoldbachBelowTwo.Certificates.Rows170GHreplBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000

namespace GoldbachBelowTwo.Rows170G

open GoldbachBelowTwo
open Rows170
open SignedWeight

/-- The three retained Fast8 replacement keys, matching the source declaration `replS_eq`. -/
def fast8ReplacementKeys : List (List ℕ) := [[4, 6], [0, 4], [2, 4]]

private lemma rowsG_cast_mul_sum (L : List Row) (c : ℝ) :
    (L.map (fun r => (r.amp : ℝ) * c)).sum =
      (((L.map Row.amp).sum : ℚ) : ℝ) * c := by
  induction L with
  | nil => simp
  | cons r L ih =>
      simp only [List.map_cons, List.sum_cons, ih, Rat.cast_add, add_mul]

/-- The amplitude total used by the Fast8 list, replayed by the kernel. -/
theorem rowsG_amp_sum_fast8_replay :
    (rowsG.map Row.amp).sum = (3747960713 / 5000000 : ℚ) := by
  decide +kernel

/-- Fast8 budget from the full 190-row shipped error bounds.
The replacement error bounds remain explicit inputs to this theorem. -/
theorem rowsFast8_budget_of_rows190_bounds
    (R : Rows170PremisesEv) (errNew : List ℕ → ℝ)
    (hRough : R.eRough ≤ 5 / 10 ^ 7 + 2 / 10 ^ 50 + 1 / 10 ^ 100)
    (hRow : ∀ r ∈ GoldbachBelowTwo.Rows170.rows,
      R.err r.1 ≤ 5 / 10 ^ 7 + 2 / 10 ^ 50 + 1 / 10 ^ 100)
    (hNew : ∀ key ∈ fast8ReplacementKeys,
      errNew key ≤ 5 / 10 ^ 7 + 2 / 10 ^ 50 + 1 / 10 ^ 100) :
    18 * R.eRough +
      (rowsG.map (fun r => (r.amp : ℝ) *
        (if r.1 ∈ fast8ReplacementKeys then errNew r.1 else R.err r.1))).sum
      ≤ 18 * (21323 / 10 ^ 9) := by
  let cap : ℝ := 5 / 10 ^ 7 + 2 / 10 ^ 50 + 1 / 10 ^ 100
  have hsum :
      (rowsG.map (fun r => (r.amp : ℝ) *
        (if r.1 ∈ fast8ReplacementKeys then errNew r.1 else R.err r.1))).sum
      ≤ (rowsG.map (fun r => (r.amp : ℝ) * cap)).sum := by
    apply List.sum_le_sum
    intro r hr
    apply mul_le_mul_of_nonneg_left _ (amp_nonneg r)
    by_cases hk : r.1 ∈ fast8ReplacementKeys
    · rw [ite_eq_left hk]
      exact hNew r.1 hk
    · rw [ite_eq_right hk]
      have hfallback : rowAtShippedPrice r ∈ rowsFallback :=
        List.mem_map.mpr ⟨r, hr, rfl⟩
      obtain ⟨s, hs, hkey, _, _⟩ :=
        rowsFallback_shipped _ hfallback
      have hskey : s.1 = r.1 := hkey.trans (by rfl)
      have hbound := hRow s hs
      simpa [cap, hskey] using hbound
  have hrough : R.eRough ≤ cap := by simpa [cap] using hRough
  calc
    18 * R.eRough +
        (rowsG.map (fun r => (r.amp : ℝ) *
          (if r.1 ∈ fast8ReplacementKeys then errNew r.1 else R.err r.1))).sum
        ≤ 18 * cap + (rowsG.map (fun r => (r.amp : ℝ) * cap)).sum :=
      add_le_add (mul_le_mul_of_nonneg_left hrough (by norm_num)) hsum
    _ = (18 + ((3747960713 / 5000000 : ℚ) : ℝ)) * cap := by
      rw [rowsG_cast_mul_sum, rowsG_amp_sum_fast8_replay]
      ring
    _ ≤ 18 * (21323 / 10 ^ 9) := by
      norm_num [cap]

end GoldbachBelowTwo.Rows170G

