import Article169.Band
import Article169.F20

/-! A finite divisor moment and the weighted cost of removing prime powers. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
open scoped Classical

namespace Article169.G20
open Finset Real Chebyshev F20

def tau (n : ℕ) : ℝ := n.divisors.card

theorem tau_mul_le (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  have hs : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro n hn
    obtain ⟨hd, hp⟩ := Nat.mem_divisors.mp hn
    obtain ⟨r, s, hr, hs, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    exact mem_image.mpr ⟨(r, s), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hr, left_ne_zero_of_mul hp⟩,
       Nat.mem_divisors.mpr ⟨hs, right_ne_zero_of_mul hp⟩⟩, rfl⟩
  have he := (card_le_card hs).trans card_image_le
  rw [card_product] at he
  unfold tau
  exact_mod_cast he

/-- The ordered factor pairs with product at most D lie in the full square. -/
private theorem convolution (D : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ Icc 1 D, ∑ d ∈ n.divisors, f d * f (n / d)) ≤
      (∑ d ∈ Icc 1 D, f d)^2 := by
  rw [sum_sigma', sq, sum_mul_sum, ← sum_product']
  let e : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  apply sum_le_sum_of_injOn e
  · rintro ⟨n,d⟩ hn ⟨m,c⟩ hm he
    obtain ⟨hd, hq⟩ := Prod.mk.inj he
    change d = c at hd
    change n / d = m / c at hq
    subst c
    have hnm : n = m := by
      calc
        n = d * (n / d) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hn).2)).symm
        _ = d * (m / d) := by rw [hq]
        _ = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hm).2)
    subst m
    rfl
  · intro x hx
    obtain ⟨⟨n,d⟩, hn, rfl⟩ := mem_image.mp hx
    obtain ⟨hn',hd⟩ := mem_sigma.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn'
    have h := Nat.dvd_of_mem_divisors hd
    have hm := Nat.le_of_dvd h1 h
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h h1, hm.trans h2⟩,
      mem_Icc.mpr ⟨Nat.div_pos hm (Nat.pos_of_dvd_of_pos h h1), (Nat.div_le_self _ _).trans h2⟩⟩
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => mul_nonneg (hf _) (hf _)

/-- A harmonic moment valid for every integer exponent, without asymptotic constants. -/
theorem divisor_moment (D k : ℕ) :
    (∑ n ∈ Icc 1 D, tau n ^ k / n) ≤ (1 + log D) ^ (2^k : ℕ) := by
  induction k with
  | zero => simpa [one_div] using Y09.harmonic_bound D
  | succ k ih =>
    rw [pow_succ 2 k, pow_mul]
    have hf (n : ℕ) : 0 ≤ tau n ^ k / n := by unfold tau; positivity
    refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun n _ => hf n) ih 2)
    apply le_trans _ (convolution D (fun n => tau n ^ k / n) hf)
    refine sum_le_sum fun n _ => ?_
    have he : tau n ^ (k+1) / n = ∑ _d ∈ n.divisors, tau n ^ k / n := by
      rw [sum_const, nsmul_eq_mul, pow_succ]
      unfold tau
      ring
    rw [he]
    refine sum_le_sum fun d hd => ?_
    have hm : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hu := tau_mul_le d (n / d)
    rw [hm] at hu
    rw [div_mul_div_comm, ← Nat.cast_mul, hm, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by unfold tau; positivity) hu _)
      (Nat.cast_nonneg _)

variable {N D k : ℕ} {c : ℕ → ℝ}

/-- Summation removes the harmonic denominator at a cost of D. -/
theorem coeff_mass (hn : threshold ≤ N) (hd : (D : ℝ) ≤ (N : ℝ) ^ (0.4985 : ℝ))
    (hk : k ≤ 9) (hc : ∀ d ∈ Icc 1 D, |c d| ≤ (1 + log N) * tau d ^ k) :
    ∑ d ∈ Icc 1 D, |c d| ≤ (D : ℝ) * (1 + log N)^513 := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hl := log_pos hN
  by_cases hz : D = 0
  · simp [hz]
  have hd1 : (1 : ℝ) ≤ D := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have hdN : (D : ℝ) ≤ N :=
    hd.trans ((Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num : (0.4985 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _))
  have hu : (∑ d ∈ Icc 1 D, tau d ^ k / d) ≤ (1 + log N)^512 := by
    refine (divisor_moment D k).trans ?_
    refine (pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hd1))
      (add_le_add le_rfl (log_le_log (zero_lt_one.trans_le hd1) hdN)) _).trans ?_
    exact pow_le_pow_right₀ (by linarith only [hl]) (Nat.pow_le_pow_right (by decide) hk)
  rw [show 513 = 512 + 1 from rfl, pow_succ, ← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg D)) (by positivity))
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun d h => (hc d h).trans ?_
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (mem_Icc.mp h).1
  rw [mul_comm (1 + log N)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← mul_div_assoc, le_div_iff₀ hd', mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp h).2)
    (by unfold tau; positivity)

private theorem cost (hn : threshold ≤ N) (hd : (D : ℝ) ≤ (N : ℝ) ^ (0.4985 : ℝ)) :
    (D : ℝ) * (1 + log N)^513 * (psi N - theta N) ≤ H N / 10^150 := by
  have h := Sector.at_tower hn
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hl := log_pos hN
  refine le_trans ?_ (Sector.tiny_bound hn)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hd (by positivity))
    (psi_sub_theta_le hN.le) (sub_nonneg.mpr (theta_le_psi _)) (by positivity)).trans ?_
  rw [Sector.tiny, sqrt_eq_rpow]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hp, log_pow, log_mul (by positivity) hl.ne',
    log_mul (by norm_num) (by positivity), log_rpow hp, log_div hp.ne' (by positivity), log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [h, Sector.log_cut h, log_two_lt_d9,
    log_le_log hl (show log N ≤ 1 + log N by linarith)]

/-- The residue and endpoint may depend on the modulus. The coefficient bound
allows an additional logarithm beyond the ninth power of the divisor function. -/
theorem weighted_powers_le (hn : threshold ≤ N) (hd : (D : ℝ) ≤ (N : ℝ) ^ (0.4985 : ℝ))
    (hk : k ≤ 9) (hc : ∀ d ∈ Icc 1 D, |c d| ≤ (1 + log N) * tau d ^ k)
    (a : ℕ → ℕ) (y : ℕ → ℝ) (hy : ∀ d ∈ Icc 1 D, y d ≤ N) :
    (∑ d ∈ Icc 1 D, |c d| * |psiAP (y d) d (a d) - thetaAP (y d) d (a d)|) ≤
      H N / 10^150 := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (coeff_mass hn hd hk hc)
    (sub_nonneg.mpr (theta_le_psi _))).trans (cost hn hd))
  rw [sum_mul]
  exact sum_le_sum fun d h => mul_le_mul_of_nonneg_left (powers_le (hy d h) d (a d)) (abs_nonneg _)

/-- Signed sums retain cancellation on both sides of the transfer. -/
theorem signed_transfer (hn : threshold ≤ N) (hd : (D : ℝ) ≤ (N : ℝ) ^ (0.4985 : ℝ))
    (hk : k ≤ 9) (hc : ∀ d ∈ Icc 1 D, |c d| ≤ (1 + log N) * tau d ^ k)
    (a : ℕ → ℕ) (y : ℕ → ℝ) (hy : ∀ d ∈ Icc 1 D, y d ≤ N) (m : ℕ → ℝ) :
    |(∑ d ∈ Icc 1 D, c d * (thetaAP (y d) d (a d) - m d)) -
      (∑ d ∈ Icc 1 D, c d * (psiAP (y d) d (a d) - m d))| ≤ H N / 10^150 := by
  rw [abs_sub_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [← mul_sub, sub_sub_sub_cancel_right, abs_mul]
  exact weighted_powers_le hn hd hk hc a y hy

/-- Weighted maximal progression errors, with either sign allowed for c. -/
theorem weighted_theta_error_log (hn : threshold ≤ N)
    (hd : (D : ℝ) ≤ (N : ℝ) ^ (0.4985 : ℝ)) (hk : k ≤ 9)
    (hc : ∀ d ∈ Icc 1 D, |c d| ≤ (1 + log N) * tau d ^ k)
    (a : ℕ → ℕ) (y : ℕ → ℝ) (hy : ∀ d ∈ Icc 1 D, y d ≤ N) :
    (∑ d ∈ Icc 1 D, |c d| * |thetaAP (y d) d (a d) - y d / (d.totient : ℝ)|) ≤
      (∑ d ∈ Icc 1 D, |c d| * |psiAP (y d) d (a d) - y d / (d.totient : ℝ)|) +
      H N / 10^150 := by
  refine le_trans ?_ (add_le_add le_rfl (weighted_powers_le hn hd hk hc a y hy))
  rw [← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  rw [← mul_add, add_comm, abs_sub_comm (psiAP _ _ _) (thetaAP _ _ _)]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (abs_nonneg _)

/-- Pure divisor powers need no additional logarithmic factor. -/
theorem weighted_theta_error_le (hn : threshold ≤ N)
    (hd : (D : ℝ) ≤ (N : ℝ) ^ (0.4985 : ℝ)) (hk : k ≤ 9)
    (hc : ∀ d ∈ Icc 1 D, |c d| ≤ tau d ^ k)
    (a : ℕ → ℕ) (y : ℕ → ℝ) (hy : ∀ d ∈ Icc 1 D, y d ≤ N) :
    (∑ d ∈ Icc 1 D, |c d| * |thetaAP (y d) d (a d) - y d / (d.totient : ℝ)|) ≤
      (∑ d ∈ Icc 1 D, |c d| * |psiAP (y d) d (a d) - y d / (d.totient : ℝ)|) +
      H N / 10^150 := by
  have hL : 1 ≤ 1 + log N := by linarith only [Sector.at_tower hn]
  have hc' (d : ℕ) (h : d ∈ Icc 1 D) : |c d| ≤ (1 + log N) * tau d ^ k :=
    (hc d h).trans (le_mul_of_one_le_left (by unfold tau; positivity) hL)
  exact weighted_theta_error_log hn hd hk hc' a y hy

/-- Specialization to the rounded endpoint of the band sieve. -/
theorem thin_theta_error (hn : threshold ≤ N) (hk : k ≤ 9)
    (hc : ∀ d ∈ Icc 1 (Thin.highStart N), |c d| ≤ tau d ^ k)
    (a : ℕ → ℕ) (y : ℕ → ℝ) (hy : ∀ d ∈ Icc 1 (Thin.highStart N), y d ≤ N) :
    (∑ d ∈ Icc 1 (Thin.highStart N), |c d| * |thetaAP (y d) d (a d) - y d / (d.totient : ℝ)|) ≤
      (∑ d ∈ Icc 1 (Thin.highStart N), |c d| * |psiAP (y d) d (a d) - y d / (d.totient : ℝ)|) +
      H N / 10^150 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from le_trans (by decide) (above hn))
  exact weighted_theta_error_le hn ((thin_level hn).trans
    (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))) hk hc a y hy

/-- The new power level fits the classical cutoff throughout this explicit
range of logarithmic losses. No bound on the BV witness is assumed elsewhere. -/
theorem level_guard (hn : threshold ≤ N) {B : ℝ} (hB : B ≤ 10^116) :
    (N : ℝ) ^ (0.4985 : ℝ) ≤ √(N : ℝ) / (log N)^B := by
  have h := K15.huge hn
  have hl : 1 < log N := by linarith only [h]
  have hp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) (above hn))
  have hL := zero_lt_one.trans hl
  have he := log_le_sub_one_of_pos (sqrt_pos.mpr hL)
  rw [log_sqrt hL.le] at he
  have hs : (10 : ℝ)^120 ≤ √(log N) := le_sqrt_of_sq_le (by linarith only [h])
  have ht := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (log N))
  rw [mul_self_sqrt hL.le] at ht
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow hp, log_div (by positivity) (by positivity), log_sqrt hp.le, log_rpow hL]
  linarith only [he, ht, sqrt_nonneg (log N), mul_le_mul_of_nonneg_right hB (log_pos hl).le]

end Article169.G20
