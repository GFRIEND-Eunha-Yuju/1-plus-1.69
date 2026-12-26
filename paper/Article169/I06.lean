import Article169.Separated

/-! Group the early quadratic form by its actual progression moduli. -/

set_option autoImplicit false
namespace Article169.I06
open Separated Finset

variable {N D L : ℕ}

/-- Any interval covering the early level suffices for the coefficient expansion. -/
theorem coeff_sum (hL : F12.level (Cut.low N) D ≤ L) (w : Weights) (f : ℕ → ℝ) :
    (∑ b ∈ Icc 1 L, earlyC N D w b * f b) = earlyForm N D w f := by
  simp only [earlyC, earlyForm, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hb, hq⟩ := F12.support hs ht
  have sub : Icc 1 (F12.level (Cut.low N) D) ⊆ Icc 1 L := Icc_subset_Icc le_rfl hL
  simp only [mul_assoc, ← mul_sum, sub_mul, sum_mul, sum_sub_distrib]
  rw [sum_comm (s := Icc 1 L) (t := primes (Cut.low N))]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, ite_eq_left (sub hb)]
  congr 4
  exact sum_congr rfl fun q h => ite_eq_left (sub (hq q h))

/-- The early form on the common interval for the separated sieve. -/
theorem earlyForm_eq (hL : F12.level (Cut.low N) D ≤ limit N) (w : Weights) (f : ℕ → ℝ) :
    earlyForm N D w f = ∑ b ∈ Icc 1 (limit N), earlyC N D w b * f b :=
  (coeff_sum hL w f).symm

end Article169.I06
