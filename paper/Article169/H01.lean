import Article169.Weighted

/-! Group the logarithmically weighted quadratic minorant by modulus. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.H01
open Finset Real Sift Weighted

/-- The pool condition supplies the order needed for natural subtraction. -/
theorem logAP_eq (N q : ℕ) :
    logAP N q = ∑ p ∈ pool N, log p * Band.indicator q (N - p) := by
  unfold Weighted.logAP Sift.ap
  refine sum_congr rfl fun p hp => ?_
  have h := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  simp only [Band.indicator, Q10.dvd_sub_iff_modEq h.le, mul_ite, mul_one, mul_zero]

/-- Evaluate the grouped coefficients against any function of the modulus. -/
theorem coeff_sum (N D : ℕ) (w : Finset ℕ → ℝ) (f : ℕ → ℝ) :
    (∑ q ∈ interval N D, coeff N D w q * f q) =
      ∑ s ∈ Y15.family (Cut.low N) D, ∑ t ∈ Y15.family (Cut.low N) D,
        let b := Nat.lcm (modulus s) (modulus t)
        w s * w t * (18 * f b -
          ∑ r ∈ primes (Thin.highStart N), Band.tariff N r * f (Nat.lcm r b)) := by
  simp only [interval, coeff, G12.coeff, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hb, hr⟩ := G12.support hs ht
  simp only [mul_assoc, ← mul_sum, sub_mul, sum_mul, sum_sub_distrib]
  rw [sum_comm (s := Icc 1 (G12.level N D)) (t := primes (Thin.highStart N))]
  simp only [ite_mul, zero_mul, sum_ite_eq, ite_eq_left hb]
  congr 3
  exact sum_congr rfl fun r h => ite_eq_left (hr r h)

/-- The same coefficients represent the charge at each individual complement. -/
theorem pointwise (N D : ℕ) (w : Finset ℕ → ℝ) (p : ℕ) :
    Band.charge N p * (Band.test N D w p) ^ 2 =
      ∑ q ∈ interval N D, coeff N D w q * Band.indicator q (N - p) := by
  have he (b : ℕ) :
      18 * Band.indicator b (N - p) -
        (∑ r ∈ primes (Thin.highStart N), Band.tariff N r *
          Band.indicator (Nat.lcm r b) (N - p)) =
      Band.charge N p * Band.indicator b (N - p) := by
    rw [Band.charge, sub_mul, Band.points, sum_filter, sum_mul]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [G04.indicator_lcm, ← mul_assoc]
    simp only [Band.indicator, mul_ite, mul_one, mul_zero]
  rw [coeff_sum N D w (fun q => Band.indicator q (N - p))]
  simp only [he]
  simp only [G04.indicator_lcm, Band.test, sq, sum_mul, mul_sum]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

/-- Exact weighted progression expansion for arbitrary real test weights. -/
theorem grouped (N D : ℕ) (w : Finset ℕ → ℝ) :
    Weighted.total N D w =
      ∑ q ∈ Weighted.interval N D, Weighted.coeff N D w q * Weighted.logAP N q := by
  simp only [Weighted.total, pointwise, logAP_eq, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => mul_left_comm _ _ _

end Article169.H01
