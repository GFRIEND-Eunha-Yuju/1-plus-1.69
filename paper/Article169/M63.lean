import Article169.M50

/-! The scaled first moment lost at prime divisors of N. -/

noncomputable section
set_option autoImplicit false
namespace Article169.M63
open M50 Finset Real

variable {N : ℕ}

/-- Include 2 separately and compare the odd terms to the divisor moment. -/
theorem prime_divisor_sum (hN : 0 < N) {s : Finset ℕ} (hs : s ⊆ N.primeFactors)
    {z : ℝ} (hz : 1 ≤ z) :
    (∑ p ∈ s, log p / (p : ℝ)) ≤ 1 + 2 * (log z + log 4 + log N / z) := by
  have sub : s ⊆ insert 2 (X02.divisors N) := by
    intro p hp
    have h := hs hp
    have hp2 := (Nat.prime_of_mem_primeFactors h).two_le
    rcases hp2.eq_or_lt with he | hl
    · exact mem_insert.mpr (Or.inl he.symm)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨h, hl⟩)
  have h₂ : 2 ∉ X02.divisors N := fun h => lt_irrefl 2 (mem_filter.mp h).2
  calc
    _ ≤ ∑ p ∈ insert 2 (X02.divisors N), log p / (p : ℝ) := by
      refine sum_le_sum_of_subset_of_nonneg sub fun p hp _ => ?_
      have hp1 : 1 ≤ p := by
        rcases mem_insert.mp hp with rfl | h
        · decide
        · exact (X02.divisor_prime h).one_le
      exact div_nonneg (log_nonneg (by exact_mod_cast hp1)) (Nat.cast_nonneg p)
    _ ≤ 1 + 2 * ∑ p ∈ X02.divisors N, log p / (p + 1) := by
      rw [sum_insert h₂, mul_sum]
      refine add_le_add ?_ (sum_le_sum fun p hp => ?_)
      · push_cast
        linarith only [log_two_lt_d9]
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (X02.divisor_prime hp).one_le
      have hp0 := zero_lt_one.trans_le hp1
      rw [← mul_div_assoc, div_le_div_iff₀ hp0 (by positivity)]
      linarith only [mul_nonneg (log_nonneg hp1) (sub_nonneg.mpr hp1)]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (K03.divisor_moment hN hz) (by norm_num))

/-- The split at the square root of log N works uniformly for every subset. -/
theorem sqrt_bound (hn : threshold ≤ N) {s : Finset ℕ} (hs : s ⊆ N.primeFactors) :
    (∑ p ∈ s, log p / (p : ℝ)) ≤ 5 * √(log N) := by
  have hN : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hL := Sector.at_tower hn
  have h₅ : 5 ≤ √(log N) := le_sqrt_of_sq_le (by linarith only [hL])
  have hz : 1 ≤ √(log N) := by linarith only [h₅]
  have hp := zero_lt_one.trans_le hz
  have h := prime_divisor_sum hN hs hz
  rw [show log N / √(log N) = √(log N) from
    (div_eq_iff hp.ne').mpr (mul_self_sqrt (by linarith only [hL])).symm] at h
  linarith only [h, h₅, log_le_sub_one_of_pos hp, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

/-- The capped divisor contribution needs no parity assumption. -/
theorem divisor_bound (hn : threshold ≤ N) :
    (∑ p ∈ (Level.cap N).primesLE with p ∣ N, t N p / p) ≤ 0.0001 := by
  have hL := Sector.at_tower hn
  have hlog : 0 < log N := by linarith only [hL]
  have hT : 0 < T N := by unfold T; positivity
  have hN : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  let s := (Level.cap N).primesLE.filter fun p => p ∣ N
  have hs : s ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hm, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hm, hd, hN.ne'⟩
  have he (p : ℕ) (hp : p ∈ s) : t N p / p = log p / (p : ℝ) / T N := by
    rw [t, ite_eq_left (Nat.le_of_mem_primesLE (mem_filter.mp hp).1), div_right_comm]
  rw [sum_congr rfl he, ← sum_div, div_le_iff₀ hT]
  refine (sqrt_bound hn hs).trans ?_
  have hr : (10 : ℝ)^8 ≤ √(log N) := le_sqrt_of_sq_le (by linarith only [hL])
  have h := mul_le_mul_of_nonneg_right hr (sqrt_nonneg (log N))
  rw [mul_self_sqrt hlog.le] at h
  unfold T
  linarith only [h, hlog]

end Article169.M63
