import Article169.Cut

/-! Removing high complements before the first losses and the logarithmic transfer. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open scoped Classical
namespace Article169.R59
open Finset Real Sift Joint U07 V02 Early
variable {N p q : ℕ}

/-- The original signed weight, restricted to the non-high pool. -/
def kept (N p : ℕ) : ℝ := if p ∈ Cut.keep N then combined N p else 0

private theorem four (hp : p ∈ Cut.dead N) : 4 ≤ N := by
  obtain ⟨h, _⟩ := mem_filter.mp hp
  obtain ⟨hpr, hsub, _⟩ := mem_filter.mp h
  have := (mem_filter.mp hpr).2.two_le
  omega

theorem dead_avoids (hp : p ∈ Cut.dead N) (hq : q ∈ small N ordinary) : ¬q ∣ N-p :=
  (root_iff (mem_filter.mp hp).1 ordinary).mp
    (Q13.high_rough N (N-p) (four hp) (mem_filter.mp hp).2) q hq

theorem dead_weight (hp : p ∈ Cut.dead N) : combined N p = 18 := by
  have hh := (mem_filter.mp hp).2
  have h := Q13.full N (N-p) (four hp) hh
  rw [Tables.W, ite_eq_left (Q13.high_rough N (N-p) (four hp) hh)] at h
  exact h

private theorem split_pool (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ pool N, f p = (∑ p ∈ Cut.dead N, f p) + ∑ p ∈ Cut.keep N, f p :=
  (sum_filter_add_sum_filter_not (pool N) (fun p => Sector.high (N-p) N) f).symm

/-- The entire saving occurs before the first sieve step. -/
theorem precount (N : ℕ) :
    ∑ p ∈ Cut.keep N, combined N p = (∑ p ∈ pool N, combined N p) - 18 * (Cut.dead N).card := by
  have h : ∑ p ∈ Cut.dead N, combined N p = ∑ _ ∈ Cut.dead N, (18 : ℝ) :=
    sum_congr rfl fun _ hp => dead_weight hp
  rw [split_pool N (combined N), h, sum_const, nsmul_eq_mul, mul_comm _ (18 : ℝ)]
  abel

theorem kept_sum (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ pool N, f p * kept N p = ∑ p ∈ Cut.keep N, f p * combined N p := by
  rw [Cut.keep, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  simp only [kept, Cut.keep, mem_filter, hp, true_and, mul_ite, mul_zero]

/-- Every ordinary prefix retains exactly the same high mass. -/
theorem prefix_saved {s : Finset ℕ} (hs : s ⊆ small N ordinary) :
    sumAP N s (kept N) = sumAP N s (combined N) - 18 * (Cut.dead N).card := by
  have hpr : ∀ q ∈ s, q.Prime := fun q h => is_prime N ordinary q (hs h)
  rw [expand _ _ _ hpr, expand _ _ _ hpr, kept_sum, split_pool]
  have hd : (∑ p ∈ Cut.dead N, indicator s (N-p) * combined N p) =
      ∑ _ ∈ Cut.dead N, (18 : ℝ) := by
    refine sum_congr rfl fun p hp => ?_
    rw [indicator, ite_eq_left (fun q h => dead_avoids hp (hs h)), one_mul, dead_weight hp]
  rw [hd, sum_const, nsmul_eq_mul, mul_comm _ (18 : ℝ)]
  abel

/-- The actual signed first loss can be computed using only the retained primes. -/
theorem firstLoss_eq_keep (hq : q ∈ small N ordinary) :
    firstLoss N (small N ordinary) (combined N) q =
      ∑ p ∈ Cut.keep N, indicator ((small N ordinary).filter (· < q)) (N-p) *
        (if q ∣ N-p then combined N p else 0) := by
  rw [firstLoss_eq _ _ _ (is_prime N ordinary), split_pool]
  exact add_eq_right.mpr (sum_eq_zero fun p hp => by
    rw [ite_eq_right (dead_avoids hp hq), mul_zero])

theorem firstLoss_kept (hq : q ∈ small N ordinary) :
    firstLoss N (small N ordinary) (kept N) q =
      firstLoss N (small N ordinary) (combined N) q := by
  rw [firstLoss_eq_keep hq, firstLoss_eq _ _ _ (is_prime N ordinary), Cut.keep, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  by_cases h : Sector.high (N-p) N <;> simp [kept, Cut.keep, hp, h]

/-- Only the predicted part of the loss changes, with the indicated positive sign. -/
theorem localError_kept (hq : q ∈ small N ordinary) :
    localError N (small N ordinary) (kept N) q =
      localError N (small N ordinary) (combined N) q + 18 * (Cut.dead N).card / ((q : ℝ) - 1) := by
  rw [localError, localError, firstLoss_kept hq, prefix_saved (filter_subset _ _), sub_div]
  abel

theorem remainder_eq (N : ℕ) :
    Cut.remainder N = sumAP N (small N ordinary) (kept N) := by
  rw [expand _ _ _ (is_prime N ordinary), kept_sum, Cut.remainder]
  refine sum_congr rfl fun p hp => ?_
  have hr : Tables.rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N-p :=
    root_iff (mem_filter.mp hp).1 ordinary
  simp only [Tables.W, indicator, ← hr, combined, ite_mul, one_mul, zero_mul]

theorem remainder_first (N : ℕ) :
    Cut.remainder N = (∑ p ∈ Cut.keep N, combined N p) -
      ∑ q ∈ small N ordinary, firstLoss N (small N ordinary) (combined N) q := by
  rw [remainder_eq, prefix_saved (Subset.refl _), buchstab _ _ _ (is_prime N ordinary), precount]
  abel

theorem accuracy (hn : threshold ≤ N) (he : Even N) :
    |Cut.remainder N - (Net.score N - 18 * (Cut.dead N).card)| ≤ H N / 10^106 := by
  rw [remainder_eq, prefix_saved (Subset.refl _), sub_sub_sub_cancel_right]
  exact Net.accuracy hn he

end Article169.R59
