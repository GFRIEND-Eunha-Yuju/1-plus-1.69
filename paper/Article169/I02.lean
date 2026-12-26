import Article169.Separated

/-! Exact progression forms for the two independent sieve levels. -/
noncomputable section
set_option autoImplicit false

namespace Article169.I02
open Separated Finset Real Sift

/-- Expand a squared test with an arbitrary multiplier on the pool. -/
private theorem expand_test (N D : ℕ) (w : Weights) (g : ℕ → ℝ) :
    (∑ p ∈ pool N, log p * (g p * (Band.test N D w p) ^ 2)) =
      ∑ s ∈ Y15.family (Cut.low N) D, ∑ t ∈ Y15.family (Cut.low N) D,
        w s * w t * ∑ p ∈ pool N, log p *
          (g p * Band.indicator (Nat.lcm (modulus s) (modulus t)) (N - p)) := by
  simp only [Band.test, sq, sum_mul, mul_sum, G04.indicator_lcm]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun t _ ↦ sum_congr rfl fun p _ ↦ by ring

/-- The early penalty uses the same test as the constant term. -/
theorem early_eq (N D : ℕ) (w : Weights) :
    (∑ p ∈ pool N, log p * (earlyCharge N p * (Band.test N D w p) ^ 2)) =
      earlyForm N D w (Weighted.logAP N) := by
  rw [expand_test, earlyForm]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  dsimp only
  congr 1
  simp only [H01.logAP_eq, G04.indicator_lcm, mul_sum]
  rw [sum_comm (s := primes (Cut.low N)) (t := pool N), ← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [earlyCharge, sub_mul, mul_sub, sum_mul, mul_sum]
  exact congrArg₂ (· - ·) (by ring) (sum_congr rfl fun q _ ↦ by ring)

/-- Each late prime retains its own truncation level and weights. -/
theorem late_eq (N : ℕ) (d : ℕ → ℕ) (v : ℕ → Weights) :
    (∑ p ∈ pool N, log p * lateCharge N p (fun q ↦ Band.test N (d q) (v q))) =
      lateForm N d v (Weighted.logAP N) := by
  simp only [lateCharge, mul_sum]
  rw [sum_comm, lateForm]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [expand_test N (d q) (v q) (fun p ↦ Band.tariff N q * Band.indicator q (N - p))]
  simp only [H01.logAP_eq, G04.indicator_lcm, mul_sum]
  exact sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ sum_congr rfl fun p _ ↦ by ring

/-- No normalization, size bound or distribution hypothesis is required. -/
theorem score_eq (N D : ℕ) (w : Weights) (d : ℕ → ℕ) (v : ℕ → Weights) :
    score N D w d v =
      earlyForm N D w (Weighted.logAP N) - lateForm N d v (Weighted.logAP N) := by
  simp only [score, point, mul_sub, sum_sub_distrib, early_eq, late_eq]

end Article169.I02
