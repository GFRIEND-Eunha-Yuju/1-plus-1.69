import Article169.Selberg

/-! The Euler product and its logarithmic first moment control the mass
discarded by the Selberg modulus cutoff. -/

noncomputable section
set_option autoImplicit false
namespace Article169.K13
open Finset Y05 Y15 Sift

def A (N z : ℕ) : ℝ := ∏ p ∈ primes z, (1 - a N p)⁻¹

def L (N z : ℕ) : ℝ := ∑ p ∈ primes z, Real.log p * a N p

variable {N z D p : ℕ} {t : Finset ℕ}

/-- The full powerset has mass A. -/
theorem full_mass (he : Even N) (z : ℕ) :
    (∑ t ∈ (primes z).powerset, g (a N) t) = A N z := by
  unfold g A
  rw [← prod_one_add]
  refine prod_congr rfl fun p hp => ?_
  have h := sub_pos.mpr (a_mem_Ioo he (mem_filter.mp hp).2).2
  field_simp
  ring

/-- Pairing sets that differ at p gives its exact inclusion mass. -/
theorem marginal (he : Even N) (hp : p ∈ primes z) :
    (∑ t ∈ (primes z).powerset, if p ∈ t then g (a N) t else 0) = a N p * A N z := by
  have h := sub_pos.mpr (a_mem_Ioo he (mem_filter.mp hp).2).2
  rw [← full_mass he z, ← insert_erase hp, sum_powerset_insert (notMem_erase _ _),
    sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hn : p ∉ t := notMem_mono (mem_powerset.mp ht) (notMem_erase _ _)
  simp only [hn, mem_insert_self, ite_true, ite_false, g, prod_insert hn]
  field_simp
  ring

theorem log_modulus (ht : t ∈ (primes z).powerset) :
    Real.log (modulus t) = ∑ p ∈ t, Real.log p := by
  have h : ∀ p ∈ t, (p : ℝ) ≠ 0 :=
    fun p hp => by exact_mod_cast (mem_filter.mp (mem_powerset.mp ht hp)).2.ne_zero
  rw [modulus, Nat.cast_prod, Real.log_prod h]

/-- The logarithmic derivative of the full Euler product. -/
theorem log_moment (he : Even N) (z : ℕ) :
    (∑ t ∈ (primes z).powerset, g (a N) t * Real.log (modulus t)) = A N z * L N z := by
  have h (t : Finset ℕ) (ht : t ∈ (primes z).powerset) :
      g (a N) t * Real.log (modulus t) =
        ∑ p ∈ primes z, (if p ∈ t then g (a N) t else 0) * Real.log p := by
    have hf : (primes z).filter (· ∈ t) = t := by
      ext p
      rw [mem_filter, and_iff_right_of_imp (fun h => mem_powerset.mp ht h)]
    rw [log_modulus ht, mul_sum]
    simp only [ite_mul, zero_mul]
    rw [← sum_filter, hf]
  rw [sum_congr rfl h, sum_comm, L, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_mul, marginal he hp]
  ring

/-- Markov's inequality for the omitted moduli, with the endpoint D retained. -/
theorem trunc (he : Even N) (hD : 2 ≤ D) (z : ℕ) :
    Real.log D * (A N z - Selberg.G N z D) ≤ A N z * L N z := by
  rw [← log_moment he z, ← full_mass he z, Selberg.G, family, sum_filter,
    ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun t ht => ?_
  have hp : ∀ p ∈ t, p.Prime := fun p h => (mem_filter.mp (mem_powerset.mp ht h)).2
  have hg : 0 < g (a N) t := g_pos fun p h => a_mem_Ioo he (hp p h)
  split
  · have hm : 0 < modulus t := prod_pos fun p h => (hp p h).pos
    rw [sub_self, mul_zero]
    exact mul_nonneg hg.le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ modulus t from hm)))
  · rename_i h
    have hd : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have hlt : (D : ℝ) < modulus t := by exact_mod_cast lt_of_not_ge h
    rw [sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.log_lt_log hd hlt).le hg.le

/-- A lower bound in the form used to estimate the rough count. -/
theorem G_lower (he : Even N) (hD : 2 ≤ D) (z : ℕ) :
    A N z * (1 - L N z / Real.log D) ≤ Selberg.G N z D := by
  have hd := Real.log_pos (show (1 : ℝ) < D by exact_mod_cast (show 1 < D from hD))
  have h := (le_div_iff₀' hd).mpr (trunc he hD z)
  rw [mul_sub, mul_one, ← mul_div_assoc]
  exact sub_le_comm.mp h

end Article169.K13
