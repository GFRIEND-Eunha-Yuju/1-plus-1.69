import Article169.Progressions

/-! Lower bounds for the unsifted prime pool. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.U05
open Sift Real Chebyshev

/-- A prime missing from the pool divides N or equals N - 1. -/
theorem count_le {N : ℕ} (hn : threshold ≤ N) :
    (Nat.primeCounting N : ℝ) ≤ (pool N).card + 1 +
      min (H N / 10^108) (2 * log N) := by
  have hN := above hn
  have hs : Nat.primesLE N ⊆ (pool N ∪ {N - 1}) ∪ N.primeFactors := by
    intro p hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    by_cases hd : p ∣ N
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, hd, by omega⟩)
    apply Finset.mem_union_left
    by_cases he : p = N - 1
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr he)
    have hne : p ≠ N := fun h => hd (h ▸ dvd_refl N)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩, by omega, hd⟩)
  have hc := (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [Nat.primesLE_card_eq_primeCounting, Finset.card_singleton] at hc
  refine le_trans (show (Nat.primeCounting N : ℝ) ≤ (pool N).card + 1 +
    (N.primeFactors.card : ℝ) by exact_mod_cast hc) (add_le_add_right (le_min ?_ ?_) _)
  · linarith only [Q17.small hn]
  have hp : 2 ^ N.primeFactors.card ≤ N :=
    (Finset.pow_card_le_prod N.primeFactors (fun p ↦ p) 2
      (fun _ h ↦ (Nat.prime_of_mem_primeFactors h).two_le)).trans
      (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N))
  have hh := log_le_log (by positivity)
    (show (2 : ℝ) ^ N.primeFactors.card ≤ N by exact_mod_cast hp)
  rw [log_pow] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left
    (show (1 : ℝ) / 2 ≤ log 2 by linarith only [log_two_gt_d9])
    (Nat.cast_nonneg N.primeFactors.card)]

/-- Keep the log-weight saved on primes no larger than half the endpoint. -/
private theorem slack {N : ℕ} (hN : 8 ≤ N) :
    theta N + (Nat.primeCounting (N / 2) : ℝ) * log 2 ≤
      (Nat.primeCounting N : ℝ) * log N := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    theta_eq_sum_primesLE_log, ← le_sub_iff_add_le', ← nsmul_eq_mul, ← nsmul_eq_mul,
    ← Finset.sum_const, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  have hs := Nat.primesLE_mono (show N / 2 ≤ N by omega)
  refine (Finset.sum_le_sum (s := Nat.primesLE (N / 2)) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs ?_)
  · intro p hp
    have hp' := Nat.le_of_mem_primesLE hp
    have hpos : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
    rw [le_sub_iff_add_le, ← log_mul (by norm_num) hpos.ne']
    exact log_le_log (by positivity) (by exact_mod_cast (show 2 * p ≤ N by omega))
  · intro p hp _
    exact sub_nonneg.mpr (log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos)
      (by exact_mod_cast Nat.le_of_mem_primesLE hp))

/-- The square-root error is small compared with the saving at N/2. -/
private theorem scale {N : ℕ} (hn : threshold ≤ N) :
    1000 * (log N)^2 ≤ √(N : ℝ) := by
  have ht := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [ht]
  have hp := (log_pos_iff (Nat.cast_nonneg N)).mp hl
  have he := Real.pow_div_factorial_le_exp (log N / 2) (by positivity) 3
  rw [← log_sqrt (Nat.cast_nonneg N), exp_log (sqrt_pos.mpr (by linarith only [hp]))] at he
  norm_num [Nat.factorial, log_sqrt (Nat.cast_nonneg N)] at he
  linarith only [he, mul_le_mul_of_nonneg_right ht (sq_nonneg (log N)), sq_nonneg (log N)]

private theorem saving {N : ℕ} (hN : 8 ≤ N) :
    (N : ℝ) / 12 ≤ (Nat.primeCounting (N / 2) : ℝ) * log 2 * log N := by
  have hm : 4 ≤ N / 2 := by omega
  have hl : 0 < log ((N / 2 : ℕ) : ℝ) := log_pos (by exact_mod_cast (show 1 < N / 2 by omega))
  have hle := (div_le_iff₀ hl).mp (pi_ge_of_four_le hm)
  have hhalf : (1 : ℝ) / 2 ≤ log 2 := by linarith only [log_two_gt_d9]
  have hlog : log ((N / 2 : ℕ) : ℝ) ≤ log N :=
    log_le_log (by exact_mod_cast (show 0 < N / 2 by omega))
      (by exact_mod_cast (show N / 2 ≤ N by omega))
  calc
    _ ≤ ((N / 2 : ℕ) : ℝ) * (1/2) * (1/2) := by
      have hx : (N : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show N ≤ 3 * (N / 2) by omega)
      linarith only [hx]
    _ ≤ ((N / 2 : ℕ) : ℝ) * log 2 * log 2 := by gcongr
    _ ≤ ((Nat.primeCounting (N / 2) : ℝ) * log N) * log 2 := by
      exact mul_le_mul_of_nonneg_right
        (hle.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))) (by positivity)
    _ = _ := by ring

/-- Unconditional lower bound before sifting or applying the signed weight. -/
theorem pool_lower {N : ℕ} (hn : threshold ≤ N) :
    (log 2 + 1 / (16 * log N)) * N / log N ≤ ((pool N).card : ℝ) := by
  have ht := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [ht]
  have hp := (log_pos_iff (Nat.cast_nonneg N)).mp hl
  have hN : 8 ≤ N := by
    have hh := log_le_sub_one_of_pos (show 0 < (N : ℝ) by linarith only [hp])
    exact_mod_cast (show (8 : ℝ) ≤ N by linarith only [ht, hh])
  have hs := scale hn
  have hsmall : 1 + 2 * log N ≤ √(N : ℝ) := by
    linarith only [hs, ht, sq_nonneg (log N - 1)]
  have hc : (Nat.primeCounting N : ℝ) ≤ (pool N).card + √(N : ℝ) := by
    have h := (count_le hn).trans (add_le_add_right (min_le_right _ _) _)
    linarith only [h, hsmall]
  have ht' := psi_sub_theta_le hp.le
  have hpsi := psi_ge_of_seven_le (show 7 ≤ N by omega)
  have hmain : (N : ℝ) * log 2 + (Nat.primeCounting (N / 2) : ℝ) * log 2 ≤
      (pool N).card * log N + 3 * √(N : ℝ) * log N := by
    linarith only [ht', hpsi, slack hN, mul_le_mul_of_nonneg_right hc hl.le]
  have herr := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (N : ℝ))
  rw [mul_self_sqrt (Nat.cast_nonneg N)] at herr
  rw [div_le_iff₀ hl]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hmain hl.le, saving hN, herr, hp]

/-- A fixed positive coefficient, with no parity restriction. -/
theorem pool_lower_log_two {N : ℕ} (hn : threshold ≤ N) :
    0 < log 2 * N / log N ∧ log 2 * N / log N < ((pool N).card : ℝ) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp : 0 < (N : ℝ) := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg N)).mp hl)
  refine ⟨by positivity, lt_of_lt_of_le ?_ (pool_lower hn)⟩
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (lt_add_of_pos_right _ (by positivity)) hp) hl

end Article169.U05
