import Route56.Balance56

/-! A logarithmic weight with a separate account for complements with three prime factors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Base57
open Finset Sift Tables
def y : ℝ := 0.2945
def pay (N q : ℕ) : ℝ := max 0 (y - V04.size N q)
def cost (N p : ℕ) : ℝ := ∑ q ∈ (N-p).primeFactors, pay N q
def score (N p : ℕ) : ℝ := 0.178 - cost N p
def total (N : ℕ) : ℝ := ∑ p ∈ V20.survivors N, score N p
def marked (N : ℕ) : ℝ := ∑ q ∈ G19.late N, pay N q * S14.count N q
def trios (N : ℕ) := (Angle.live N).filter fun p => (N-p).primeFactorsList.length = 3
def due (N : ℕ) : ℝ := ∑ p ∈ trios N, max (score N p) 0
def clean (N : ℕ) := V20.survivors N ∩ Exceptions.clean N
def candidates (N : ℕ) := (clean N).filter fun p =>
  (N-p).primeFactorsList.length ≤ 3 ∧ 0 < score N p
def one (N : ℕ) (i : ℕ) := (V20.survivors N).filter fun p =>
  ((V20.low N (N-p)).filter (· < i)).length = 1
end Article169.Base57
