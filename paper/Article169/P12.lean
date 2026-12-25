import Article169.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.P12

private def oddPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
   67, 71, 73, 79, 83, 89, 97, 101]

set_option maxHeartbeats 1000000 in
private theorem enumeration :
    (Finset.range 102).filter (fun n => 2 < n ∧ n.Prime) = oddPrimes.toFinset := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem lower : (657 : ℝ) / 1000 < ∏ n ∈ oddPrimes.toFinset, cFactor n := by
  rw [List.prod_toFinset cFactor (show oddPrimes.Nodup by decide)]
  norm_num [oddPrimes, List.prod_cons, cFactor]

theorem finite (s : Finset ℕ) (hs : ∀ n ∈ s, n.Prime ∧ 2 < n ∧ n ≤ 101) :
    (657 : ℝ) / 1000 < ∏ n ∈ s, cFactor n := by
  refine lower.trans_le (Finset.prod_le_prod_of_subset_of_le_one₀ ?_ ?_ ?_)
  · rw [← enumeration]
    intro n hn
    obtain ⟨hp, h2, h101⟩ := hs n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2, hp⟩
  · rw [← enumeration]
    intro n hn
    have h2 : (2 : ℝ) < n := by exact_mod_cast (Finset.mem_filter.mp hn).2.1
    have hsq : (1 : ℝ) ≤ ((n : ℝ) - 1)^2 := by nlinarith
    exact sub_nonneg.mpr (div_le_self (by norm_num) hsq)
  · intro n _ _
    exact sub_le_self _ (by positivity)

end Article169.P12
