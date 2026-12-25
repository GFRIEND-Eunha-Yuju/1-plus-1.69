import Article169.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.P03

theorem aggregate (N : ℕ) (w : ℕ → ℝ) (hw : ∀ m, Two m → w m ≤ 18) :
    signed N w - loss N w ≤ 18 * (D12 N : ℝ) := by
  unfold signed loss D12
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ primes N, if Two (N - p) then (18 : ℝ) else 0 := by
      refine Finset.sum_le_sum ?_
      intro p _
      by_cases h : Two (N - p)
      · simpa [h] using hw (N - p) h
      · simp only [h, not_false_eq_true, ite_true, ite_false]
        exact sub_nonpos.mpr (le_max_left _ _)
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

end Article169.P03
