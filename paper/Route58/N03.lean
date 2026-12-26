import Route58.Base58

/-! Transpose the revised pair tariff from marked moduli to survivors. -/
set_option autoImplicit false
open scoped Classical

namespace Article169.BN03
open Finset Base58

/-- Only pairs from the first three bands contribute to the revised tariff. -/
private theorem support (x : List ℕ) :
    (if x.all (· < 3) then tariff x else 0) = tariff x := by
  by_cases h : x.all (· < 3) = true
  · exact ite_eq_left h
  rw [ite_eq_right h]
  unfold tariff
  split <;> simp_all

/-- Count each pair of distinct prime divisors once, retaining repeated labels. -/
theorem trans {N : ℕ} (hn : threshold ≤ N) :
    Base58.weighted N = ∑ p ∈ V20.survivors N,
      (((((V20.low N (N-p)).sublistsLen 2).map Base58.tariff).sum : ℤ) : ℝ) / 10^7 := by
  unfold weighted
  simp only [← Prime55.count_eq, S14.count, ← sum_boole, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter]
  unfold rate
  rw [← sum_div, ← Int.cast_sum, BF19.mark_sum hn hp tariff support]

end Article169.BN03
