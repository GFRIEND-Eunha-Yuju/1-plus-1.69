import Article169.Deficit

/-! Chebyshev's five factorial sums and the size of the unsifted pool. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical
namespace Article169.V12
open Sift Real Chebyshev Finset Moment Joint
open ArithmeticFunction hiding log id

private def T (x : ℝ) : ℝ := ∑ i ∈ Ioc 0 ⌊x⌋₊, log i

/-- Count multiples in the divisor expansion of the logarithm. -/
private theorem triangular {m N : ℕ} (hm : m ≤ N) :
    (∑ i ∈ Ioc 0 m, log i) = ∑ d ∈ Ioc 0 N, ((m / d : ℕ) : ℝ) * Λ d := by
  calc
    _ = ∑ i ∈ range m, log ((i : ℝ) + 1) := by
      rw [sum_log_eq_log_factorial, sum_log_add_one_eq_log_factorial]
    _ = ∑ i ∈ range m, ∑ d ∈ Ioc 0 N, if d ∣ i + 1 then Λ d else 0 := by
      refine sum_congr rfl fun i hi => ?_
      have he : (Ioc 0 N).filter (fun d => d ∣ i + 1) = (i+1).divisors := by
        ext d
        simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
        refine ⟨fun h => ⟨h.2, by omega⟩, fun h => ⟨⟨?_, ?_⟩, h.1⟩⟩
        · exact Nat.pos_of_dvd_of_pos h.1 (Nat.succ_pos _)
        · exact (Nat.le_of_dvd (Nat.succ_pos _) h.1).trans
            ((Nat.succ_le_of_lt (mem_range.mp hi)).trans hm)
      rw [← sum_filter, he, vonMangoldt_sum, Nat.cast_add, Nat.cast_one]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]

private theorem scaled (N k : ℕ) :
    T ((N : ℝ) / k) = ∑ d ∈ Ioc 0 N, ((N / d / k : ℕ) : ℝ) * Λ d := by
  rw [T, Nat.floor_div_natCast, Nat.floor_natCast, triangular (Nat.div_le_self N k)]
  refine sum_congr rfl fun d _ => ?_
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm k d]

private theorem weight_le (q : ℕ) :
    (q : ℝ) + (↑(q / 30) : ℝ) ≤ 1 + (↑(q / 2) : ℝ) + (↑(q / 3) : ℝ) + (↑(q / 5) : ℝ) := by
  exact_mod_cast (show q + q / 30 ≤ 1 + q / 2 + q / 3 + q / 5 by omega)

private theorem five (N : ℕ) :
    T N + T (N / 30 : ℝ) ≤ psi N + T (N / 2 : ℝ) + T (N / 3 : ℝ) + T (N / 5 : ℝ) := by
  have e (k : ℕ) := scaled N k
  have e₁ := e 1
  have e₂ := e 2
  have e₃ := e 3
  have e₅ := e 5
  have e₃₀ := e 30
  simp only [Nat.cast_ofNat, Nat.cast_one, div_one, Nat.div_one] at e₁ e₂ e₃ e₅ e₃₀
  rw [e₁, e₂, e₃, e₅, e₃₀, psi, Nat.floor_natCast]
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro d _
  simpa only [add_mul, one_mul] using
    mul_le_mul_of_nonneg_right (weight_le (N / d)) (vonMangoldt_nonneg (n := d))

/-- The linear coefficient after cancellation of the terms in x log x. -/
private def coeff : ℝ := (14 * log 2 + 9 * log 3 + 5 * log 5) / 30

set_option maxRecDepth 8192 in
private theorem coeff_lower : (9212919 : ℝ) / 10^7 < coeff := by
  have h₃ := log_le_sub_one_of_pos (show (0 : ℝ) < (2:ℝ)^84 / (3:ℝ)^53 by positivity)
  have h₅ := log_le_sub_one_of_pos (show (0 : ℝ) < (2:ℝ)^202 / (5:ℝ)^87 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow, log_pow] at h₃ h₅
  norm_num at h₃ h₅
  unfold coeff
  linarith only [h₃, h₅, log_two_gt_d9]

/-- A finite lower estimate for ψ with a logarithmic error. -/
theorem psi_lower {N : ℕ} (hn : 30 ≤ N) :
    (9212919 : ℝ) / 10^7 * N - 5 * log N - 1 < psi N := by
  have hN : (30 : ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0 : ℝ) < N := by linarith only [hN]
  have a := le_sum_log (show (1 : ℝ) ≤ N by linarith only [hN])
  have b := le_sum_log (show (1 : ℝ) ≤ N / 30 by linarith only [hN])
  have c := sum_log_le (show (1 : ℝ) ≤ N / 2 by linarith only [hN])
  have d := sum_log_le (show (1 : ℝ) ≤ N / 3 by linarith only [hN])
  have e := sum_log_le (show (1 : ℝ) ≤ N / 5 by linarith only [hN])
  have ht : log 30 = log 2 + log 3 + log 5 := by
    rw [← log_mul (by norm_num) (by norm_num), ← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [log_div hp.ne' (by norm_num), ht] at b
  rw [log_div hp.ne' (by norm_num)] at c d e
  have hf := five N
  unfold T at hf
  have hk := mul_lt_mul_of_pos_right coeff_lower hp
  unfold coeff at hk
  linarith only [a, b, c, d, e, hf, hk, log_two_gt_d9,
    log_nonneg (show (1 : ℝ) ≤ 3 by norm_num), log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)]

/-- Removing excluded primes costs at most a quadratic in log N in ψ units. -/
theorem pool_lower {N : ℕ} (hn : threshold ≤ N) :
    (92129 : ℝ) / 100000 * N / log N < ((pool N).card : ℝ) := by
  have ht := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [ht]
  have hp := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg N)).mp hl)
  have hN : 30 ≤ N := by
    exact_mod_cast (show (30 : ℝ) ≤ N by linarith only [ht, log_le_sub_one_of_pos hp])
  have he := pow_div_factorial_le_exp (log N) hl.le 3
  rw [exp_log hp] at he
  norm_num [Nat.factorial] at he
  have herr : 2 * (log N)^2 + 6 * log N + 1 ≤ (19 : ℝ) / 10^7 * N := by
    linarith only [he, mul_le_mul_of_nonneg_right ht (sq_nonneg (log N)),
      sq_nonneg (log N - 1), ht]
  have hc := (U05.count_le hn).trans (add_le_add_right (min_le_right _ _) _)
  rw [div_lt_iff₀ hl]
  linarith only [psi_lower hN, psi_le_primeCounting_mul_log N,
    mul_le_mul_of_nonneg_right hc hl.le, herr]

/-- Compare with the full coefficient in U05, including its secondary term. -/
theorem improves_U05 {N : ℕ} (hn : threshold ≤ N) :
    log 2 + 1 / (16 * log N) < (92129 : ℝ) / 100000 := by
  have ht := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [ht]
  have h : 1 / (16 * log N) < 1 / 100 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [ht]
  linarith only [h, log_two_lt_d9]

/-- Apply the sharp density bound to the enlarged principal term. -/
theorem principal_lower {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    (1531626 : ℝ) / 10000 * H N < principal N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h₁ := mul_le_mul_of_nonneg_left (sharp_density hn he)
    (show 0 ≤ (92129 : ℝ) / 100000 * N / log N by positivity)
  have h₂ := mul_lt_mul_of_pos_right (pool_lower hn) (positive_density he ordinary)
  have hid : (92129 : ℝ) / 100000 * N / log N * (9236/1000 * CN N / log N) =
      92129/100000 * (9236/1000 * H N) := by unfold H; ring
  unfold principal
  linarith only [h₁, h₂, hid, P13.hpos (above hn)]

/-- A sufficient bound on the signed deficit. -/
theorem pooled_of_deficit {N : ℕ} (hn : threshold ≤ N) (he : Even N) {er : ℝ}
    (h : deficit N ≤ (588162/10000 + 18*er) * H N) : Pooled N er := by
  apply (criterion N er).mpr
  have hr : R < (943464 : ℝ) / 10000 := by norm_num [R]
  linarith only [h, principal_lower hn he, mul_lt_mul_of_pos_right hr (P13.hpos (above hn))]

end Article169.V12
