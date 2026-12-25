import Article169.Truncation

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.Q09

theorem exact_sift (s : Finset ℕ) (m : ℕ) :
    (if ∀ p ∈ s, ¬ p ∣ m then (1 : ℝ) else 0) =
      ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * (if ∀ p ∈ t, p ∣ m then (1 : ℝ) else 0) := by
  calc
    _ = ∏ p ∈ s, (1 + (-1 : ℝ) * (if p ∣ m then 1 else 0)) := by
      rw [← Finset.prod_boole (s := s) (p := fun p => ¬ p ∣ m)]
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases h : p ∣ m <;> simp [h]
    _ = _ := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_boole]

end Article169.Q09
