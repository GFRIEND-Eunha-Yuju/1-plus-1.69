import Article169.Thin

/-! Prime powers in the maximal progression error at the tower threshold.
The historical BVMax theorem quantifies its two constants existentially.
Here the conversion cost and the admissible logarithmic loss are explicit. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
open scoped Classical

namespace Article169.F20
open Finset Real Chebyshev
open ArithmeticFunction hiding log id

/-- Inclusive endpoints, as in the classical progression estimate. -/
def psiAP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊ with n ≡ a [MOD q], vonMangoldt n

def thetaAP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊ with n ≡ a [MOD q] ∧ n.Prime, log n

theorem powers_le {N : ℕ} {x : ℝ} (hx : x ≤ N) (q a : ℕ) :
    |psiAP x q a - thetaAP x q a| ≤ psi N - theta N := by
  let s := (Icc 1 ⌊x⌋₊).filter (fun n => n ≡ a [MOD q])
  have he : thetaAP x q a = ∑ n ∈ s with n.Prime, vonMangoldt n := by
    unfold s thetaAP
    rw [filter_filter]
    exact sum_congr rfl fun n hn => (vonMangoldt_apply_prime (mem_filter.mp hn).2.2).symm
  rw [he, psiAP, ← sum_filter_add_sum_filter_not s Nat.Prime vonMangoldt,
    add_sub_cancel_left, abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg),
    psi_sub_theta_eq_sum_not_prime]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
  intro n hn
  obtain ⟨hs,hp⟩ := mem_filter.mp hn
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hs).1
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,h2.trans (Nat.floor_mono hx)⟩,hp⟩

private theorem cost {N D : ℕ} (hn : threshold ≤ N)
    (hd : (D : ℝ) ≤ (N : ℝ) ^ (0.498 : ℝ)) :
    (D : ℝ) * (psi N - theta N) ≤ H N / 10^150 := by
  have hl := Sector.at_tower hn
  have hL : 0 < log N := by linarith only [hl]
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  apply le_trans _ (Sector.tiny_bound hn)
  calc
    _ ≤ (N : ℝ) ^ (0.498 : ℝ) * (2 * √(N : ℝ) * log N) :=
      mul_le_mul hd (psi_sub_theta_le hN.le) (sub_nonneg.mpr (theta_le_psi _)) (by positivity)
    _ ≤ Sector.tiny N := by
      rw [Sector.tiny, sqrt_eq_rpow]
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity), log_rpow hp,
        log_mul (by positivity) hL.ne', log_mul (by norm_num) (by positivity),
        log_rpow hp, log_div hp.ne' (by positivity), log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [hl, Sector.log_cut hl, log_two_lt_d9,
        log_le_log hL (show log N ≤ 1 + log N by linarith)]

/-- The residue and endpoint can vary independently with the modulus.
No distribution hypothesis or coprimality is needed for this transfer. -/
theorem theta_error_le {N D : ℕ} (hn : threshold ≤ N)
    (hd : (D : ℝ) ≤ (N : ℝ) ^ (0.498 : ℝ)) (a : ℕ → ℕ) (y : ℕ → ℝ)
    (hy : ∀ q ∈ Icc 1 D, y q ≤ N) :
    (∑ q ∈ Icc 1 D, |thetaAP (y q) q (a q) - y q / (q.totient : ℝ)|) ≤
      (∑ q ∈ Icc 1 D, |psiAP (y q) q (a q) - y q / (q.totient : ℝ)|) + H N / 10^150 := by
  have h := cost hn hd
  have hc : (∑ _q ∈ Icc 1 D, (psi N - theta N)) ≤ H N / 10^150 := by
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    exact h
  refine le_trans ?_ (add_le_add le_rfl hc)
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [add_comm]
  refine (abs_sub_le _ (psiAP (y q) q (a q)) _).trans (add_le_add ?_ le_rfl)
  rw [abs_sub_comm]
  exact powers_le (hy q hq) q (a q)

/-- The maximal theorem's logarithmic level covers the required power for
every loss exponent through 10^116. This is a range check, not a bound on its witness. -/
theorem level_guard {N : ℕ} (hn : threshold ≤ N) {B : ℝ} (hB : B ≤ 10^116) :
    (N : ℝ) ^ (0.498 : ℝ) ≤ √(N : ℝ) / (log N)^B := by
  have h := K15.huge hn
  have hl : 1 < log N := by linarith only [h]
  have hp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) (above hn))
  have he := log_le_sub_one_of_pos (sqrt_pos.mpr (zero_lt_one.trans hl))
  rw [log_sqrt (zero_lt_one.trans hl).le] at he
  have hs : (10 : ℝ)^120 ≤ √(log N) := le_sqrt_of_sq_le (by linarith only [h])
  have ht := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (log N))
  rw [mul_self_sqrt (zero_lt_one.trans hl).le] at ht
  have hL := zero_lt_one.trans hl
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow hp, log_div (by positivity) (by positivity), log_sqrt hp.le, log_rpow hL]
  linarith only [he, ht, sqrt_nonneg (log N), mul_le_mul_of_nonneg_right hB (log_pos hl).le]

/-- Rounding the high endpoint up still leaves room below the progression level. -/
theorem thin_level {N : ℕ} (hn : threshold ≤ N) :
    (Thin.highStart N : ℝ) ≤ (N : ℝ) ^ (0.498 : ℝ) := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hx := one_le_rpow hN.le (by norm_num : (0 : ℝ) ≤ 0.2945)
  refine le_trans (b := 2 * (N : ℝ)^ (0.2945 : ℝ)) ?_ ?_
  · unfold Thin.highStart Cut.z
    linarith only [hx, Nat.ceil_lt_add_one (zero_le_one.trans hx)]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity), log_rpow hp, log_rpow hp]
  linarith only [Sector.at_tower hn, log_two_lt_d9]

theorem thin_theta_error {N : ℕ} (hn : threshold ≤ N) (a : ℕ → ℕ) (y : ℕ → ℝ)
    (hy : ∀ q ∈ Icc 1 (Thin.highStart N), y q ≤ N) :
    (∑ q ∈ Icc 1 (Thin.highStart N), |thetaAP (y q) q (a q) - y q / (q.totient : ℝ)|) ≤
      (∑ q ∈ Icc 1 (Thin.highStart N), |psiAP (y q) q (a q) - y q / (q.totient : ℝ)|) +
      H N / 10^150 :=
  theta_error_le hn (thin_level hn) a y hy

end Article169.F20
