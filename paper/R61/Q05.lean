import R61.Base61

/-! A three-factor correction for repeated first-band charges. The mixed
moment is retained exactly at points with one first-band divisor, while the
second factorial moment pays for every point with at least two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.BQ05
open Finset Base60 Base61
variable {N p : ℕ}

private theorem pair_cover {k : ℕ} (hk : k ≠ 1) :
    (k : ℝ) ≤ 2 * (k.choose 2 : ℝ) := by
  suffices k ≤ 2 * k.choose 2 by exact_mod_cast this
  cases k with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    omega

/-- The three-factor correction removes repeated first-band charges from the
mixed first-band/middle-band count. -/
theorem isolate (N : ℕ) :
    cross N ≤
      (∑ p ∈ V20.survivors N with a N p = 1, (c N p : ℝ)) + 2 * triple N := by
  rw [cross, triple, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  by_cases ha : a N p = 1
  · simp [ha]
  rw [ite_eq_right ha, zero_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pair_cover ha) (Nat.cast_nonneg _)

end Article169.BQ05
