import Article169.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.P11

theorem telescoping (s : Finset ℕ) (hs : ∀ n ∈ s, 102 ≤ n) :
    (100 : ℝ) / 101 ≤ ∏ n ∈ s, cFactor n := by
  have interval (m : ℕ) (hm : 101 ≤ m) :
      (∏ n ∈ Finset.Icc 102 m, cFactor n) =
        (100 : ℝ) / 101 * ((m : ℝ) / (m - 1)) := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [Finset.Icc_eq_empty_of_lt (show (101 : ℕ) < 102 by decide)]
      norm_num
    | succ m hm ih =>
      have hm' : (101 : ℝ) ≤ m := by exact_mod_cast hm
      have hpos : 0 < (m : ℝ) := by linarith
      have hsub : 0 < (m : ℝ) - 1 := by linarith
      rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ hm), ih, cFactor,
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      ring
  let m := 101 + s.sup id
  have hm : 101 ≤ m := Nat.le_add_right _ _
  have hsub : s ⊆ Finset.Icc 102 m := by
    intro n hn
    have hn' : n ≤ s.sup id := Finset.le_sup (f := id) hn
    exact Finset.mem_Icc.mpr ⟨hs n hn, hn'.trans (Nat.le_add_left _ _)⟩
  calc
    (100 : ℝ) / 101 ≤ ∏ n ∈ Finset.Icc 102 m, cFactor n := by
      rw [interval m hm]
      have hm' : (101 : ℝ) ≤ m := by exact_mod_cast hm
      exact le_mul_of_one_le_right (by norm_num)
        ((one_le_div (by linarith : 0 < (m : ℝ) - 1)).mpr (by linarith))
    _ ≤ ∏ n ∈ s, cFactor n := by
      apply Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      · intro n hn
        have hn' : (102 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hsq : (1 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := one_le_pow₀ (by linarith)
        exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hsq)
      · intro n _ _
        exact sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))

end Article169.P11
