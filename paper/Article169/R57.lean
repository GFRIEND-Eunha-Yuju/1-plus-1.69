import Article169.Cut

/-! Exact removal of the high sector from the signed weight and the pooled sieve. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.R57
open Finset Sift Tables Joint

variable {N : ℕ}

/-- Every high complement contributes exactly eighteen on any finite support. -/
theorem sum_split (hn : threshold ≤ N) (s : Finset ℕ) :
    (∑ p ∈ s, W N (N - p)) =
      (∑ p ∈ s with ¬Sector.high (N - p) N, W N (N - p)) +
        18 * ((s.filter fun p ↦ Sector.high (N - p) N).card : ℝ) := by
  rw [← sum_filter_add_sum_filter_not s (fun p ↦ Sector.high (N - p) N), add_comm]
  congr 1
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun p hp ↦ Q13.full N _ (tower_facts.2.1.trans hn) (mem_filter.mp hp).2

theorem pool_split (hn : threshold ≤ N) :
    (∑ p ∈ pool N, W N (N - p)) = Cut.remainder N + 18 * ((Cut.dead N).card : ℝ) :=
  sum_split hn (pool N)

/-- On all primes the count to subtract is the full high-sector count. -/
theorem primes_split (hn : threshold ≤ N) :
    (∑ p ∈ primes N, W N (N - p)) =
      (∑ p ∈ primes N with ¬Sector.high (N - p) N, W N (N - p)) +
        18 * (Sector.highB N : ℝ) :=
  sum_split hn (primes N)

theorem primes_cut (hn : threshold ≤ N) :
    (∑ p ∈ primes N with ¬Sector.high (N - p) N, W N (N - p)) =
      signed N (W N) - 18 * (Sector.highB N : ℝ) :=
  eq_sub_of_add_eq (primes_split hn).symm

/-- Zeroing the high sector before sieving gives exactly the retained pool sum. -/
theorem sumAP_cut (N : ℕ) :
    sumAP N (small N ordinary)
      (fun p ↦ if Sector.high (N - p) N then 0 else combined N p) = Cut.remainder N := by
  rw [expand _ _ _ (is_prime N ordinary), Cut.remainder, Cut.keep, sum_filter]
  refine sum_congr rfl fun p hp ↦ ?_
  have hr : rough N (N - p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N - p := root_iff hp ordinary
  by_cases h : Sector.high (N - p) N
  · simp [h]
  simp only [h, not_false_eq_true, ↓reduceIte, W, indicator, ← hr, combined,
    ite_mul, one_mul, zero_mul]

theorem sumAP_split (hn : threshold ≤ N) :
    sumAP N (small N ordinary) (combined N) =
      sumAP N (small N ordinary)
        (fun p ↦ if Sector.high (N - p) N then 0 else combined N p) +
      18 * ((Cut.dead N).card : ℝ) := by
  rw [on_pool, pool_split hn, sumAP_cut]

end Article169.R57
