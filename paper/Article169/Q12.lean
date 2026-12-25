import Article169.Truncation

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.Q12
open Article169.Tables

theorem queries_length_le (xs : List ℕ) (hx : xs.length ≤ 11) :
    (queries xs).length ≤ 650 := by
  have ht : (xs.filter (· < 16)).length ≤ 11 :=
    (List.length_filter_le _ _).trans hx
  have hu : (xs.filter fun i => 16 ≤ i ∧ i < 24).length ≤ 11 :=
    (List.length_filter_le _ _).trans hx
  have hz : (if 0 ∈ xs then [[2001]] else [] : List (List ℕ)).length ≤ 1 := by
    split <;> decide
  have h₁ := (Nat.choose_le_choose 1 ht).trans (by decide : Nat.choose 11 1 ≤ 11)
  have h₂ := (Nat.choose_le_choose 2 ht).trans (by decide : Nat.choose 11 2 ≤ 55)
  have h₃ := (Nat.choose_le_choose 3 ht).trans (by decide : Nat.choose 11 3 ≤ 165)
  have h₄ := (Nat.choose_le_choose 4 ht).trans (by decide : Nat.choose 11 4 ≤ 330)
  simp only [queries, List.flatMap_cons, List.flatMap_nil, List.length_append,
    List.length_sublistsLen, List.length_map, List.length_cons, List.length_nil]
  omega

set_option maxRecDepth 4096 in
theorem row_abs_sign (r : Row) (hr : r ∈ rows) : |r.sign| = 1 := by
  have h : rows.all (fun s => decide (|s.sign| = 1)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem abs_incidence_le (xs : List ℕ) (hx : xs.length ≤ 11) (r : Row) (hr : r ∈ rows) :
    |incidence (queries xs) r| ≤ 650 := by
  have hc : (queries xs).count r.key ≤ 650 := by
    apply le_trans _ (queries_length_le xs hx)
    apply List.count_le_length
  have hs : |(if r.key == [2001] then -r.sign else r.sign)| = 1 := by
    split <;> simp only [abs_neg, row_abs_sign r hr]
  rw [incidence, abs_mul, hs, one_mul, abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast hc

theorem abs_incidence_real_le (xs : List ℕ) (hx : xs.length ≤ 11) (r : Row) (hr : r ∈ rows) :
    |(incidence (queries xs) r : ℝ)| ≤ 650 := by
  exact_mod_cast abs_incidence_le xs hx r hr

end Article169.Q12
