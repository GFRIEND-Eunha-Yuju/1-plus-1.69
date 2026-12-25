import Article169.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.P04

theorem weighted (b : ℝ) (N : ℕ) (w : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ p ∈ primes N, 0 ≤ w p ∧ w p ≤ M) :
    freeSum N w - wedgeSum b N w ≤ M * (D b N : ℝ) := by
  have fits_of_free {m : ℕ} (hf : freeTwo m) (hn : ¬ wedge b m) : Fits b m := by
    rcases hf with hm | ⟨r, q, hr, hq, hlt, heq⟩
    · exact Or.inl hm
    · exact Or.inr ⟨r, q, hr, hq, hlt.le, heq,
        le_of_not_gt fun h => hn ⟨r, q, hr, hq, hlt, heq, h⟩⟩
  calc
    freeSum N w - wedgeSum b N w ≤
        ∑ _p ∈ (primes N).filter (fun p => Fits b (N - p)), M := by
      unfold freeSum wedgeSum
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hw₀, hwM⟩ := hw p hp
      have hbound : 0 ≤ (if Fits b (N - p) then M else 0) := by
        split
        · exact hM
        · exact le_rfl
      by_cases hf : freeTwo (N - p)
      · by_cases hn : wedge b (N - p)
        · rw [ite_eq_left hf, ite_eq_left hn, sub_self]
          exact hbound
        · rw [ite_eq_left hf, ite_eq_right hn, sub_zero, ite_eq_left (fits_of_free hf hn)]
          exact hwM
      · rw [ite_eq_right hf]
        refine le_trans (sub_nonpos.mpr ?_) hbound
        split
        · exact hw₀
        · exact le_rfl
    _ = M * (D b N : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl

end Article169.P04
