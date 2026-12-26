import Article169.M50

/-! A uniform bound for the square-denominator prime sum in the Selberg moments. -/
set_option autoImplicit false
namespace Article169.M64
open Article169.M50 Finset Real

/-- Half the difference of the two shifted kernels dominates the square kernel. -/
theorem sum_log_div_sq_le {n : ℕ} (hn : 2 ≤ n) :
    (∑ p ∈ n.primesLE, log p / (p : ℝ)^2) ≤ log 2 + 1 := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  refine le_trans ?_ (Z03.kernel_gap hn)
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun p hp => ?_
  have h : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
  have h₀ := zero_lt_one.trans h
  have hm := sub_pos.mpr h
  have hl := log_nonneg h.le
  calc
    _ = 2 * log p / (p : ℝ)^2 := (mul_div_assoc _ _ _).symm
    _ ≤ 2 * log p / (((p : ℝ) - 1) * ((p : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    _ = _ := by field_simp; ring

variable {N : ℕ}

/-- Keep the dependence on the logarithmic scale explicit. -/
theorem sum_t_div_sq_bound (hn : threshold ≤ N) :
    (∑ p ∈ (Level.cap N).primesLE, t N p / (p : ℝ)^2) ≤ (log 2 + 1) / T N := by
  have hc : 2 ≤ Level.cap N := by
    have := Level.twice hn
    have := K14.two_le_D hn
    omega
  have ht : 0 < T N := by unfold T; linarith only [Sector.at_tower hn]
  refine le_trans ?_ (div_le_div_of_nonneg_right (sum_log_div_sq_le hc) ht.le)
  rw [sum_div]
  refine le_of_eq (sum_congr rfl fun p hp => ?_)
  rw [t, ite_eq_left (Nat.le_of_mem_primesLE hp), div_right_comm]

theorem sum_t_div_sq_le (hn : threshold ≤ N) :
    (∑ p ∈ (Level.cap N).primesLE, t N p / (p : ℝ)^2) ≤ 0.0001 := by
  refine (sum_t_div_sq_bound hn).trans ?_
  unfold T
  apply (div_le_iff₀ (by linarith only [Sector.at_tower hn])).mpr
  linarith only [Sector.at_tower hn, log_two_lt_d9]

end Article169.M64
