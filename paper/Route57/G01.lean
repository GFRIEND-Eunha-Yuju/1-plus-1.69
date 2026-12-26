import Route57.Base57

/-! Transpose logarithmic charges on distinct prime divisors of surviving complements. -/
set_option autoImplicit false
namespace Article169.BG01
open Finset Real Base57

variable {N p q : ℕ}

theorem pay_nonneg (N q : ℕ) : 0 ≤ pay N q := le_max_left _ _

/-- The upper endpoint is excluded even when the real power is integral. -/
theorem size_lt_iff (hn : threshold ≤ N) :
    V04.size N q < y ↔ q < Thin.highStart N := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  rw [V04.size, y, Thin.highStart, Cut.z, Nat.lt_ceil]
  rcases q.eq_zero_or_pos with rfl | hq
  · norm_num [rpow_pos_of_pos h0]
  rw [div_lt_iff₀ (log_pos hN), ← log_rpow h0,
    log_lt_log_iff (by exact_mod_cast hq) (rpow_pos_of_pos h0 _)]

theorem pay_pos_iff (hn : threshold ≤ N) :
    0 < pay N q ↔ q < Thin.highStart N := by
  rw [pay, lt_max_iff, lt_self_iff_false, false_or, sub_pos, size_lt_iff hn]

theorem pay_eq (hn : threshold ≤ N) (hq : q ∈ G19.late N) :
    pay N q = y - V04.size N q := by
  have h := (F18.mem_late.mp (mem_filter.mp hq).1).2.2
  exact max_eq_right (sub_nonneg.mpr ((size_lt_iff hn).mpr h).le)

/-- Roughness supplies the inclusive lower endpoint. A divisor of a surviving
complement cannot be a prime divisor of the target. -/
theorem paid_factors (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    ((N-p).primeFactors.filter fun q => 0 < pay N q) =
      (G19.late N).filter fun q => q ∣ N-p := by
  classical
  obtain ⟨hpool, hr⟩ := mem_filter.mp hp
  ext q
  rw [mem_filter, mem_filter, pay_pos_iff hn]
  constructor
  · rintro ⟨hf, hu⟩
    obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp hf
    exact ⟨mem_filter.mpr ⟨F18.mem_late.mpr ⟨hq, F09.low_le_of_rough hn hr hf, hu⟩,
      F11.not_dvd_of_hit hpool hq hd⟩, hd⟩
  · rintro ⟨hq, hd⟩
    obtain ⟨hpr, _, hu⟩ := F18.mem_late.mp (mem_filter.mp hq).1
    exact ⟨Nat.mem_primeFactors.mpr ⟨hpr, hd, (zero_lt_one.trans hr.1).ne'⟩, hu⟩

theorem cost_eq (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    cost N p = ∑ q ∈ G19.late N with q ∣ N-p, pay N q := by
  rw [cost, ← paid_factors hn hp]
  exact (sum_filter_of_ne fun q _ h => lt_of_le_of_ne (pay_nonneg N q) (Ne.symm h)).symm

theorem cost_nonneg (N p : ℕ) : 0 ≤ cost N p :=
  sum_nonneg fun q _ => pay_nonneg N q

theorem marked_nonneg (N : ℕ) : 0 ≤ marked N :=
  sum_nonneg fun q _ => mul_nonneg (pay_nonneg N q) (by unfold S14.count; positivity)

/-- Each late prime is charged once per survivor hit, regardless of its exponent. -/
theorem sum_cost (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, cost N p) = marked N := by
  rw [sum_congr rfl (fun p hp => cost_eq hn hp), marked]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

theorem transpose (hn : threshold ≤ N) :
    Base57.total N = 0.178 * ((V20.survivors N).card : ℝ) - Base57.marked N := by
  simp only [total, score, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_cost hn]
  rw [mul_comm]

end Article169.BG01
