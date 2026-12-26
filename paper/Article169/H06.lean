import Article169.Weighted
import Article169.G09
import Article169.G03

/-! Logarithmic weights for the band test, retaining the singleton gap. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.H06
open Finset Real Band

variable {N d p : ℕ} {w : Finset ℕ → ℝ}

private theorem log_bounds (hp : p ∈ Sift.pool N) :
    0 ≤ log p ∧ log p ≤ log N := by
  obtain ⟨hlt, hpr⟩ := mem_filter.mp (mem_filter.mp hp).1
  exact ⟨log_nonneg (by exact_mod_cast hpr.one_le),
    log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (mem_range.mp hlt).le)⟩

private theorem rebate_nonneg (hp : p ∈ Sift.pool N) :
    0 ≤ (log N - log p) * pay N p := by
  rw [G09.pay_eq hp]
  exact mul_nonneg (sub_nonneg.mpr (log_bounds hp).2)
    (add_nonneg (le_max_right _ _) (G09.gap_nonneg N p))

/-- Keep the actual logarithm of each prime on the payment side. -/
theorem pointwise_log (hn : threshold ≤ N) (hp : p ∈ Sift.pool N)
    (hd : 1 ≤ d) (hw : w ∅ = 1) :
    log p * (charge N p * (test N d w p)^2) + log p * G09.gap N p ≤ log p * pay N p := by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (G09.pointwise_gap hn hp hd hw) (log_bounds hp).1

/-- Replacing the prime logarithm by the endpoint is valid for the nonnegative payment. -/
theorem pointwise_gap (hn : threshold ≤ N) (hp : p ∈ Sift.pool N)
    (hd : 1 ≤ d) (hw : w ∅ = 1) :
    log p * (charge N p * (test N d w p)^2) + log p * G09.gap N p ≤ log N * pay N p := by
  refine (pointwise_log hn hp hd hw).trans ?_
  rw [← sub_nonneg, ← sub_mul]
  exact rebate_nonneg hp

/-- The full logarithmic saving is available in addition to the singleton gap. -/
theorem total_rebate (hn : threshold ≤ N) (hd : 1 ≤ d) (hw : w ∅ = 1) :
    Weighted.total N d w + (∑ p ∈ Sift.pool N, log p * G09.gap N p) +
      (∑ p ∈ Sift.pool N, (log N - log p) * pay N p) ≤
      log N * (raw N + 18 * ((Cut.dead N).card : ℝ)) := by
  rw [Weighted.total, ← G03.sum_pool, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  refine (add_le_add (pointwise_log hn hp hd hw) le_rfl).trans_eq ?_
  rw [sub_mul, add_comm, sub_add_cancel]

/-- The weighted test and singleton gap together fit the full band payment. -/
theorem total_gap (hn : threshold ≤ N) (hd : 1 ≤ d) (hw : w ∅ = 1) :
    Weighted.total N d w + (∑ p ∈ Sift.pool N, log p * G09.gap N p) ≤
      log N * (raw N + 18 * ((Cut.dead N).card : ℝ)) := by
  rw [Weighted.total, ← G03.sum_pool, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun _ hp => pointwise_gap hn hp hd hw

/-- Charge high-sector primes at their own logarithms instead of the endpoint. -/
theorem total_gap_dead (hn : threshold ≤ N) (hd : 1 ≤ d) (hw : w ∅ = 1) :
    Weighted.total N d w + (∑ p ∈ Sift.pool N, log p * G09.gap N p) ≤
      log N * raw N + 18 * ∑ p ∈ Cut.dead N, log p := by
  have sub : Cut.dead N ⊆ Sift.pool N := filter_subset _ _
  have hs : (∑ p ∈ Cut.dead N, (log N - log p) * pay N p) ≤
      ∑ p ∈ Sift.pool N, (log N - log p) * pay N p :=
    sum_le_sum_of_subset_of_nonneg sub fun _ hp _ => rebate_nonneg hp
  rw [sum_congr rfl (fun p hp => by rw [G03.pay_dead hn hp] :
    ∀ p ∈ Cut.dead N, (log N - log p) * pay N p = (log N - log p) * 18),
    ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul] at hs
  linarith only [total_rebate hn hd hw, hs]

end Article169.H06
