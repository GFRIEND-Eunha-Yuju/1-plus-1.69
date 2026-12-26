import Article169.Thin

/-! Centered logarithmic moments of the full Selberg product at an arbitrary cutoff. -/
set_option autoImplicit false
namespace Article169.F14
open Finset Real Y05 Y15 Sift

variable {N z p : ℕ}

/-- The logarithmic first moment vanishes after centering. -/
theorem centered_first (he : Even N) (z : ℕ) :
    (∑ u ∈ (primes z).powerset, g (a N) u * (log (modulus u) - K13.L N z)) = 0 := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, K13.log_moment he, K13.full_mass he, sub_self]

/-- Pairing subsets across p leaves just the shift due to the inclusion of p. -/
theorem centered_marginal (he : Even N) (hp : p ∈ primes z) :
    (∑ u ∈ (primes z).powerset,
      if p ∈ u then g (a N) u * (log (modulus u) - K13.L N z) else 0) =
      log p * (1 - a N p) * (a N p * K13.A N z) := by
  calc
    _ = log p * (1 - a N p) *
          (∑ u ∈ (primes z).powerset, if p ∈ u then g (a N) u else 0) +
        a N p * (∑ u ∈ (primes z).powerset, g (a N) u * (log (modulus u) - K13.L N z)) := by
      rw [← insert_erase hp]
      simp only [sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun u hu => ?_
      have hpu : p ∉ u := notMem_mono (mem_powerset.mp hu) (notMem_erase _ _)
      have hs : u ⊆ primes z := (mem_powerset.mp hu).trans (erase_subset _ _)
      have hl : log (modulus (insert p u)) = log p + log (modulus u) := by
        rw [K13.log_modulus (mem_powerset.mpr (insert_subset hp hs)),
          K13.log_modulus (mem_powerset.mpr hs), sum_insert hpu]
      have hg : g (a N) (insert p u) = a N p / (1 - a N p) * g (a N) u :=
        prod_insert hpu
      have hd := sub_pos.mpr (a_mem_Ioo he (mem_filter.mp hp).2).2
      simp only [hpu, mem_insert_self, ite_false, ite_true, zero_add, hl, hg]
      field_simp
      ring
    _ = _ := by rw [K13.marginal he hp, centered_first he, mul_zero, add_zero]

/-- The unnormalized variance is the total mass times the sum of local variances. -/
theorem variance (he : Even N) (z : ℕ) :
    (∑ u ∈ (primes z).powerset, g (a N) u * (log (modulus u) - K13.L N z)^2) =
      K13.A N z * ∑ p ∈ primes z, (log p)^2 * a N p * (1 - a N p) := by
  let w := fun u => g (a N) u * (log (modulus u) - K13.L N z)
  have hw : (∑ u ∈ (primes z).powerset, w u) = 0 := centered_first he z
  have expand (u : Finset ℕ) (hu : u ∈ (primes z).powerset) :
      g (a N) u * (log (modulus u) - K13.L N z)^2 =
        (∑ p ∈ primes z, (if p ∈ u then w u else 0) * log p) - w u * K13.L N z := by
    have hf : (primes z).filter (· ∈ u) = u := by
      ext p
      rw [mem_filter, and_iff_right_of_imp (fun h => mem_powerset.mp hu h)]
    simp only [ite_mul, zero_mul]
    rw [← sum_filter, hf, ← mul_sum, ← K13.log_modulus hu, ← mul_sub, sq, ← mul_assoc]
  rw [sum_congr rfl expand, sum_sub_distrib, ← sum_mul, hw, zero_mul, sub_zero,
    sum_comm, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_mul]
  unfold w
  rw [centered_marginal he hp]
  ring

end Article169.F14
