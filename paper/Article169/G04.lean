import Article169.Band

/-! Progression entries and the quadratic minorant on the prime pool. -/
noncomputable section
set_option autoImplicit false

namespace Article169.G04
open Finset Band

theorem count_eq (N d : ℕ) :
    Sift.ap N (fun _ => 1) d = ∑ p ∈ Sift.pool N, indicator d (N-p) := by
  refine sum_congr rfl fun p hp => ?_
  have h := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  simp only [indicator, Q10.dvd_sub_iff_modEq h.le]

/-- The two divisibility tests may share prime factors. -/
theorem indicator_lcm (a b m : ℕ) :
    indicator (Nat.lcm a b) m = indicator a m * indicator b m := by
  by_cases h : a ∣ m <;> simp [indicator, Nat.lcm_dvd_iff, h]

/-- Each entry is the total signed charge on one progression. -/
theorem entry_eq (N d : ℕ) :
    entry N d = ∑ p ∈ Sift.pool N, charge N p * indicator d (N-p) := by
  simp only [entry, count_eq, indicator_lcm, mul_sum]
  rw [sum_comm (s := primes (Thin.highStart N)), ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [charge, sub_mul, points, sum_filter, sum_mul]
  simp only [indicator, mul_ite, mul_one, mul_zero]

/-- Expanding the square gives the progression form for arbitrary real weights. -/
theorem form_eq (N D : ℕ) (w : Finset ℕ → ℝ) :
    form N D w = minor N D w := by
  simp only [form, entry_eq, mul_sum, indicator_lcm]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm, minor]
  refine sum_congr rfl fun p _ => ?_
  simp only [test, sq, sum_mul, mul_sum]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

end Article169.G04
