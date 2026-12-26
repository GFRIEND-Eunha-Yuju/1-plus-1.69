import Route57.Base57

/-! The logarithmic budget for distinct prime factors of a complement. -/
set_option autoImplicit false

namespace Article169.BG02
open scoped Classical
open Finset Real Base57

variable {N m : ℕ}

/-- The product of the distinct prime factors divides the integer. -/
theorem sum_size_le (N m : ℕ) :
    ∑ q ∈ m.primeFactors, V04.size N q ≤ V04.size N m := by
  by_cases hm : m = 0
  · simp [hm, V04.size]
  have hq (q : ℕ) (hq : q ∈ m.primeFactors) : (q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hp : 0 < ∏ q ∈ m.primeFactors, q :=
    prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  unfold V04.size
  rw [← sum_div, ← log_prod hq, ← Nat.cast_prod]
  exact div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast hp)
    (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)))
    (log_natCast_nonneg N)

/-- The normalized sizes sum to at most one, even for repeated prime factors. -/
theorem sum_size (hn : 1 < N) (hm : m ≤ N) :
    ∑ q ∈ m.primeFactors, V04.size N q ≤ 1 := by
  by_cases h : m = 0
  · simp [h]
  refine (sum_size_le N m).trans ?_
  exact (div_le_one (log_pos (by exact_mod_cast hn : (1:ℝ) < N))).mpr
    (log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h) (by exact_mod_cast hm))

/-- Each factor pays at least the shortfall of its size from the cutoff. -/
theorem cost_bound (N p : ℕ) :
    ((N-p).primeFactors.card : ℝ) * y ≤ cost N p + V04.size N (N-p) := by
  have h := sum_le_sum (s := (N-p).primeFactors) fun q _ =>
    (show y ≤ pay N q + V04.size N q from sub_le_iff_le_add.mp (le_max_right _ _))
  rw [sum_const, nsmul_eq_mul, sum_add_distrib] at h
  exact h.trans (add_le_add le_rfl (sum_size_le N (N-p)))

/-- Squarefreeness identifies the number of distinct factors with the list length.
The complement is strictly smaller than the target. -/
theorem score_lt (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ Base57.clean N) :
    score N p < 1.178 - ((N-p).primeFactorsList.length : ℝ) * y := by
  obtain ⟨hs,hc⟩ := mem_inter.mp hp
  obtain ⟨hpr,hlt,_,_,hsq⟩ := Exceptions.conditions hc (mem_filter.mp hs).2
  have hlog : 0 < log N := log_pos (by exact_mod_cast (show 1 < N from above hn))
  have hsize : V04.size N (N-p) < 1 :=
    (div_lt_one hlog).mpr (log_lt_log
      (by exact_mod_cast Nat.sub_pos_of_lt hlt : (0:ℝ) < (N-p : ℕ))
      (by exact_mod_cast Nat.sub_lt (hpr.pos.trans hlt) hpr.pos))
  have h := cost_bound N p
  rw [Nat.primeFactors, List.toFinset_card_of_nodup hsq.nodup_primeFactorsList] at h
  unfold score
  linarith only [h,hsize]

/-- Four or more prime factors leave no positive score. -/
theorem vanish (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ Base57.clean N)
    (h : 4 ≤ (N-p).primeFactorsList.length) : Base57.score N p ≤ 0 := by
  have h4 : (4:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast h
  refine (score_lt hn hp).le.trans ?_
  unfold y
  linarith only [h4]

end Article169.BG02
