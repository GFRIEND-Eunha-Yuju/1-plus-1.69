import Article169.Q02

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Article169.Q16

def Q (N r : ℕ) : Finset ℕ :=
  (primes N).filter fun q =>
    r < q ∧ r * q < N ∧ (N - r * q).Prime ∧ (q : ℝ) ^ b170 < (r : ℝ)

theorem offDiag_card (N : ℕ) :
    ((Q02.pairs N).filter (fun x => x.1 < x.2)).card =
      ∑ r ∈ (primes N).filter (fun r : ℕ => 0.41175 * Real.log N < Real.log r),
        (Q N r).card := by
  rw [Q02.pairs, Finset.filter_filter, Finset.card_filter, Finset.sum_product,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hl : 0.41175 * Real.log N < Real.log r
  · rw [ite_eq_left hl, Q, Finset.card_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : r < q
    · simp [h, h.le, hl]
    · simp [h]
  · simp [hl]

end Article169.Q16
