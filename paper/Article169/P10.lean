import Article169.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.P10

private theorem exponent_ne_zero (j t : ℕ) (ht : 1 ≤ t) : E j t ≠ 0 := by
  cases j with
  | zero => exact Nat.ne_of_gt ht
  | succ j =>
    rw [E]
    exact pow_ne_zero _ (by decide : (10 : ℕ) ≠ 0)

theorem odd_five (j : ℕ) (t : ℕ) (ht : 1 ≤ t) :
    ((E (j+1) t).primeFactors.filter (fun p => 2 < p)) = {5} := by
  rw [E, Nat.primeFactors_pow 10 (exponent_ne_zero j t ht)]
  have h5 : Nat.Prime 5 := by decide
  rw [show (10 : ℕ) = 2 * 5 by rfl, Nat.primeFactors_mul (by decide) (by decide),
    Nat.prime_two.primeFactors, h5.primeFactors]
  decide

theorem cn (j t : ℕ) (ht : 1 ≤ t) : CN (E (j+1) t) = C2 * (4/3) := by
  rw [CN, odd_five j t ht, Finset.prod_singleton]
  norm_num

theorem parity (j t : ℕ) (ht : 1 ≤ t) : Even (E (j+1) t) := by
  rw [E, even_iff_two_dvd]
  exact dvd_pow (by decide : 2 ∣ (10 : ℕ)) (exponent_ne_zero j t ht)

end Article169.P10
