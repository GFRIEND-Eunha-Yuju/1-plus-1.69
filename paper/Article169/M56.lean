import Article169.M50

/-! Euler product control for the inclusive level and the odd prime divisors. -/

set_option autoImplicit false
namespace Article169.M56
open M50 Finset Real

variable {N : ℕ}

/-- Both parts of the box contain only odd primes. -/
theorem box_spec (N : ℕ) : ∀ p ∈ box N, p.Prime ∧ 2 < p := by
  intro p hp
  rcases mem_union.mp hp with h | h
  · obtain ⟨hne, hle⟩ := mem_erase.mp h
    have hpr := (Nat.mem_primesLE.mp hle).2
    exact ⟨hpr, hpr.two_le.lt_of_ne hne.symm⟩
  · exact ⟨X02.divisor_prime h, (mem_filter.mp h).2⟩

/-- Split the divisor contribution at the square root of the logarithm. -/
theorem box_moment (hn : threshold ≤ N) :
    ∑ p ∈ box N, log p / (p + 1) ≤ T N + 2 * √(log N) + 5 := by
  have hN : 0 < N := lt_of_lt_of_le (by decide) (above hn)
  have hcap := log_le_log (show (0 : ℝ) < Level.cap N by exact_mod_cast Level.pos hn)
    (Level.cap_le N)
  rw [log_rpow (show (0 : ℝ) < N by exact_mod_cast hN)] at hcap
  let P := (Level.cap N).primesLE.erase 2
  have hfirst := Moment.first (Level.pos hn) P (erase_subset _ _)
  have hL : 1 ≤ log N := by linarith only [Sector.at_tower hn]
  have hz : 1 ≤ √(log N) := le_sqrt_of_sq_le (by simpa using hL)
  have hz0 := zero_lt_one.trans_le hz
  have hdiv := K03.divisor_moment hN hz
  rw [show log N / √(log N) = √(log N) from
    (div_eq_iff hz0.ne').mpr (mul_self_sqrt (zero_le_one.trans hL)).symm] at hdiv
  have hcross : 0 ≤ ∑ p ∈ P ∩ X02.divisors N, log p / (p + 1) := by
    refine sum_nonneg fun p hp => div_nonneg (log_nonneg ?_) (by positivity)
    exact_mod_cast (X02.divisor_prime (mem_inter.mp hp).2).one_le
  change (∑ p ∈ P ∪ X02.divisors N, log p / (p + 1)) ≤ _
  refine (le_add_of_nonneg_right hcross).trans ?_
  rw [sum_union_inter]
  unfold T
  linarith only [hfirst, hcap, hdiv, log_le_sub_one_of_pos hz0,
    log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

/-- Odd square dilates amplify the squarefree mass of the enlarged box. -/
theorem box_mass (hn : threshold ≤ N) :
    123 / 100 * Moment.mass (box N) ≤ T N + 2 * √(log N) + 405 := by
  have ha : 1000 ≤ T N + 2 * √(log N) + 5 := by
    unfold T
    linarith only [Sector.at_tower hn, sqrt_nonneg (log N)]
  have h := Dilate.amplified (box N) (fun p hp => (box_spec N p hp).1)
    (fun hp => (box_spec N 2 hp).2.false) _ ha (box_moment hn)
  linarith only [h]

/-- The finite Euler product at level exponent 249/1000 requires no parity assumption. -/
theorem factor_bound (hn : threshold ≤ N) :
    ∏ p ∈ box N, X02.factor p ≤ 0.252 * log N := by
  have hp := box_spec N
  have hf := X02.factor_prod_nonneg (s := box N) fun p h => (hp p h).1
  have h := mul_le_mul_of_nonneg_right (Moment.correction_lower _ hp) hf
  rw [mul_assoc, ← prod_mul_distrib] at h
  have eq : (∏ p ∈ box N, (1 - 1/(p : ℝ)) * X02.factor p) = 1 := by
    refine prod_eq_one fun p hh => ?_
    have h₁ : 1 < (p : ℝ) := by exact_mod_cast (hp p hh).1.one_lt
    rw [X02.factor, one_div, mul_inv_cancel₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h₁)).ne']
  rw [eq, mul_one] at h
  have hl := Sector.at_tower hn
  have hz : 10^8 ≤ √(log N) := le_sqrt_of_sq_le (le_trans (by norm_num) hl)
  have hs := mul_le_mul_of_nonneg_right hz (sqrt_nonneg (log N))
  rw [mul_self_sqrt (by linarith only [hl] : 0 ≤ log N)] at hs
  have hm := box_mass hn
  unfold T at hm
  linarith only [h, hm, hs, hl]

end Article169.M56
