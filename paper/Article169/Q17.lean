import Article169.Truncation

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.Q17

theorem small {N : ℕ} (hn : threshold ≤ N) :
    (N.primeFactors.card : ℝ) * 10^8 ≤ H N / 10^100 := by
  have ht := Sector.at_tower hn
  have hl : 0 < Real.log N := by linarith only [ht]
  have hnR : 0 < (N : ℝ) :=
    zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg N)).mp hl)
  have hnN : 0 < N := by exact_mod_cast hnR
  have hp : 2 ^ N.primeFactors.card ≤ N :=
    (Finset.pow_card_le_prod N.primeFactors (fun p ↦ p) 2
      (fun _ h ↦ (Nat.prime_of_mem_primeFactors h).two_le)).trans
      (Nat.le_of_dvd hnN (Nat.prod_primeFactors_dvd N))
  have hc : (N.primeFactors.card : ℝ) ≤ 2 * Real.log N := by
    have hpow : (2 : ℝ) ^ N.primeFactors.card ≤ N := by exact_mod_cast hp
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hhalf : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    linarith only [hlog, mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg N.primeFactors.card)]
  have he := Real.pow_div_factorial_le_exp (Real.log N) hl.le 11
  rw [Real.exp_log hnR] at he
  have hs : (2 : ℝ) * 10^8 * 10^100 ≤
      65 / 100 * (Real.log N)^8 / (Nat.factorial 11 : ℝ) := by
    calc
      _ ≤ 65 / 100 * ((10 : ℝ)^16)^8 / (Nat.factorial 11 : ℝ) := by
        norm_num [Nat.factorial]
      _ ≤ _ := by gcongr
  unfold H
  rw [div_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2 * Real.log N * 10^8 * ((Real.log N)^2 * 10^100) := by gcongr
    _ = (2 * 10^8 * 10^100) * (Real.log N)^3 := by ring
    _ ≤ (65 / 100 * (Real.log N)^8 / (Nat.factorial 11 : ℝ)) * (Real.log N)^3 :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = 65 / 100 * ((Real.log N)^11 / (Nat.factorial 11 : ℝ)) := by ring
    _ ≤ CN N * N := mul_le_mul (Sector.cn N).le he (by positivity)
      (by linarith only [Sector.cn N])

end Article169.Q17
