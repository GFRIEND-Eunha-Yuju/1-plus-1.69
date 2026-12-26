import Article169.Dilate

/-! A lower bound for the logarithmic prime moment with denominator p + 1. -/

set_option autoImplicit false
namespace Article169.Z03
open Finset Real

/-- Group the logarithm of the factorial by prime, including all prime powers. -/
private theorem factorial_log (n : ℕ) :
    log n.factorial = ∑ p ∈ n.primesLE, (n.factorial.factorization p : ℝ) * log p := by
  have hs : n.factorial.primeFactors = n.primesLE := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1, h.1⟩,
      fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1, n.factorial_ne_zero⟩⟩
  have he := Nat.prod_primeFactors_pow_factorization n.factorial_ne_zero
  rw [hs] at he
  have hprod : (n.factorial : ℝ) = ∏ p ∈ n.primesLE, (p : ℝ)^n.factorial.factorization p := by
    exact_mod_cast he
  rw [hprod, log_prod]
  · simp only [log_pow]
  · intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero)

/-- Legendre's bound on each exponent gives the moment with denominator p - 1. -/
theorem pred_lower {n : ℕ} (hn : 0 < n) :
    log n - 1 ≤ ∑ p ∈ n.primesLE, log p / ((p : ℝ) - 1) := by
  have hf := le_sum_log_nat n
  rw [sum_log_eq_log_factorial, factorial_log] at hf
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hn : (0 : ℝ) < n)
  rw [mul_sub, mul_one, mul_sum]
  refine hf.trans (sum_le_sum fun p hp => ?_)
  have h := Nat.prime_of_mem_primesLE hp
  have hv : (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) :=
    (Nat.cast_le.mpr (Nat.factorization_factorial_le_div_pred h n)).trans Nat.cast_div_le
  rw [Nat.cast_sub h.one_le, Nat.cast_one] at hv
  refine (mul_le_mul_of_nonneg_right hv (log_nonneg (by exact_mod_cast h.one_le))).trans_eq ?_
  ring

/-- The difference of the two kernels is bounded by a consecutive difference. -/
private theorem step {x : ℝ} (hx : 2 ≤ x) :
    log x / (x - 1) - log x / (x + 1) ≤
      2 * (log x + 1) / (x - 1) - 2 * (log (x + 1) + 1) / x := by
  have hx1 : 1 < x := by linarith
  have hp : 0 < x := zero_lt_one.trans hx1
  have hm := sub_pos.mpr hx1
  have hl : (x - 1) * (log (x + 1) - log x) ≤ 1 := by
    have h := log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
    rw [log_div (by positivity) hp.ne'] at h
    refine (mul_le_mul_of_nonneg_left h hm.le).trans ?_
    field_simp
    linarith
  calc
    _ = 2 * log x / ((x - 1) * (x + 1)) := by field_simp; ring
    _ ≤ 2 * log x / ((x - 1) * x) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (log_nonneg hx1.le))
        (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hm.le)
    _ ≤ _ := by
      field_simp
      linarith only [hl]

/-- Summing over all integers from two to n bounds the cost of changing denominators. -/
theorem kernel_gap {n : ℕ} (hn : 2 ≤ n) :
    (∑ p ∈ n.primesLE, log p / ((p : ℝ) - 1)) -
      (∑ p ∈ n.primesLE, log p / ((p : ℝ) + 1)) ≤ 2 * (log 2 + 1) := by
  let f (i : ℕ) := -(2 * (log i + 1) / ((i : ℝ) - 1))
  have hs : n.primesLE ⊆ Ico 2 (n + 1) := by
    intro p hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact mem_Ico.mpr ⟨hpr.two_le, Nat.lt_succ_of_le hle⟩
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Ico 2 (n + 1), (log i / ((i : ℝ) - 1) - log i / ((i : ℝ) + 1)) := by
      refine sum_le_sum_of_subset_of_nonneg hs fun i hi _ => ?_
      have h : (2 : ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (log_nonneg (by linarith))
        (by linarith) (by linarith))
    _ ≤ ∑ i ∈ Ico 2 (n + 1), (f (i + 1) - f i) := by
      refine sum_le_sum fun i hi => ?_
      simpa only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, neg_sub_neg] using
        step (x := (i : ℝ)) (by exact_mod_cast (mem_Ico.mp hi).1)
    _ = f (n + 1) - f 2 := sum_Ico_sub f (Nat.le_succ_of_le hn)
    _ ≤ _ := by
      have hf : f (n + 1) ≤ 0 := by
        have hl : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by simp)
        simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        exact neg_nonpos.mpr (by positivity)
      have h2 : f 2 = -(2 * (log 2 + 1)) := by norm_num [f]
      rw [h2, sub_neg_eq_add]
      exact add_le_of_nonpos_left hf

/-- Explicit cost of Legendre's bound and the denominator change. -/
theorem first_lower_explicit {n : ℕ} (hn : 2 ≤ n) :
    log n - (3 + 2 * log 2) ≤ ∑ p ∈ n.primesLE, log p / ((p : ℝ) + 1) := by
  linarith only [pred_lower (show 0 < n by omega), kernel_gap hn]

/-- Uniform lower bound for the first prime moment in the pooled sieve. -/
theorem first_lower {n : ℕ} (hn : 2 ≤ n) :
    log n - 10 ≤ ∑ p ∈ n.primesLE, log p / ((p : ℝ) + 1) := by
  exact le_trans (sub_le_sub_left (by linarith only [log_two_lt_d9] :
    3 + 2 * log 2 ≤ 10) _) (first_lower_explicit hn)

end Article169.Z03
