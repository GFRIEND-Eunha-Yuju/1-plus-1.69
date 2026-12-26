import Article169.Thin

/-! A one-sided second moment bound for the retained Selberg mass. -/
noncomputable section
set_option autoImplicit false
namespace Article169.F15
open Finset Real Y05 Y15 Sift K13

variable {N z D : ℕ} {c B : ℝ}

/-- The first moment cancels the cross term for any real shift. -/
theorem shifted_moment (he : Even N) (z : ℕ) (c : ℝ) :
    (∑ u ∈ (primes z).powerset, g (a N) u * (log (modulus u) - K13.L N z + c)^2) =
      (∑ u ∈ (primes z).powerset, g (a N) u * (log (modulus u) - K13.L N z)^2) +
        K13.A N z * c^2 := by
  calc
    _ = (∑ u ∈ (primes z).powerset, g (a N) u * (log (modulus u) - K13.L N z)^2) +
        ((∑ u ∈ (primes z).powerset, g (a N) u * log (modulus u)) -
          (∑ u ∈ (primes z).powerset, g (a N) u) * K13.L N z) * (2 * c) +
        (∑ u ∈ (primes z).powerset, g (a N) u) * c^2 := by
      simp only [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [log_moment he z, full_mass he z, sub_self, zero_mul, add_zero]

/-- Only moduli strictly larger than D are charged to the shifted square. -/
theorem shifted_tail (he : Even N) (hd : 2 ≤ D) (hgap : 0 < log D - K13.L N z + c) :
    (log D - K13.L N z + c)^2 * (K13.A N z - Selberg.G N z D) ≤
      ∑ u ∈ (primes z).powerset, g (a N) u * (log (modulus u) - K13.L N z + c)^2 := by
  rw [← full_mass he z, Selberg.G, family, sum_filter, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun u hu => ?_
  have hg : 0 < g (a N) u :=
    g_pos fun p hp => a_mem_Ioo he (mem_filter.mp (mem_powerset.mp hu hp)).2
  split
  · rw [sub_self, mul_zero]
    exact mul_nonneg hg.le (sq_nonneg _)
  · rename_i hout
    have hd' : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have hl := log_lt_log hd' (show (D : ℝ) < modulus u by exact_mod_cast lt_of_not_ge hout)
    rw [sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgap.le (by linarith only [hl]) 2) hg.le

/-- Cantelli's lower bound given an upper bound on the normalized variance.
Only the shifted gap needs to be positive. -/
theorem cantelli (he : Even N) (hd : 2 ≤ D) (_hc : 0 < c)
    (hgap : 0 < log D - K13.L N z + c)
    (hB : (∑ u ∈ (primes z).powerset, g (a N) u * (log (modulus u) - K13.L N z)^2) ≤
      K13.A N z * B) :
    K13.A N z * (1 - (B + c^2) / (log D - K13.L N z + c)^2) ≤ Selberg.G N z D := by
  have h := shifted_tail he hd hgap
  rw [shifted_moment he z c] at h
  have hb := h.trans (add_le_add hB le_rfl)
  rw [← mul_add] at hb
  have hdiv := (le_div_iff₀' (pow_pos hgap 2)).mpr hb
  rw [mul_sub, mul_one, ← mul_div_assoc]
  exact sub_le_comm.mp hdiv

end Article169.F15
