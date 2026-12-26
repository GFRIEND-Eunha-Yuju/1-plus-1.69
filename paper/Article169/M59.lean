import Article169.M50

/-! Uniform bounds for the first prime moment at an exponential cutoff. -/
noncomputable section
set_option autoImplicit false
namespace Article169.M59
open Article169.M50 Finset Real

/-- The moment with denominator p lies between the two adjacent prime kernels. -/
private theorem integer_bounds {n : ℕ} (hn : 2 ≤ n) :
    log n - (3 + 2 * log 2) ≤ (∑ p ∈ n.primesLE, log p / (p : ℝ)) ∧
    (∑ p ∈ n.primesLE, log p / (p : ℝ)) ≤ log n + 4.78 := by
  refine ⟨(Z03.first_lower_explicit hn).trans ?_, le_trans ?_ (Window.bracket hn).2⟩
  · refine sum_le_sum fun p hp => ?_
    have h := Nat.prime_of_mem_primesLE hp
    exact div_le_div_of_nonneg_left (log_nonneg (by exact_mod_cast h.one_le))
      (by exact_mod_cast h.pos) (by linarith)
  · refine sum_le_sum fun p hp => ?_
    have h := Nat.prime_of_mem_primesLE hp
    exact div_le_div_of_nonneg_left (log_nonneg (by exact_mod_cast h.one_le))
      (sub_pos.mpr (by exact_mod_cast h.one_lt)) (sub_le_self _ zero_le_one)

/-- Above the first prime, rounding down loses at most log (3/2). -/
theorem F_bounds_five {x : ℝ} (hx : 0 ≤ x) : x - 5 ≤ F x ∧ F x ≤ x + 5 := by
  let n := ⌊exp x⌋₊
  change x - 5 ≤ (∑ p ∈ n.primesLE, log p / (p : ℝ)) ∧
    (∑ p ∈ n.primesLE, log p / (p : ℝ)) ≤ x + 5
  have hfloor : exp x < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  by_cases hn : 2 ≤ n
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < (n : ℝ) := by linarith only [hn']
    have hu : log n ≤ x := (log_le_iff_le_exp hp).mpr (Nat.floor_le (exp_pos x).le)
    have hl := log_le_log (exp_pos x)
      (show exp x ≤ 3 / 2 * (n : ℝ) by linarith only [hfloor, hn'])
    rw [log_exp, log_mul (by norm_num) hp.ne'] at hl
    obtain ⟨h₁, h₂⟩ := integer_bounds hn
    constructor
    · linarith only [h₁, hl, log_two_lt_d9, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3/2)]
    · linarith only [h₂, hu]
  · have hempty : n.primesLE = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      exact hn ((Nat.prime_of_mem_primesLE hp).two_le.trans (Nat.le_of_mem_primesLE hp))
    have hsmall : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    have hl := log_lt_log (exp_pos x) (show exp x < 2 by linarith only [hfloor, hsmall])
    rw [log_exp] at hl
    rw [hempty, sum_empty]
    constructor <;> linarith only [hx, hl, log_two_lt_d9]

/-- Uniform error budget for the truncated Selberg moments, including x = 0. -/
theorem F_bounds {x : ℝ} (hx : 0 ≤ x) : x - 10 ≤ F x ∧ F x ≤ x + 10 := by
  obtain ⟨hl, hu⟩ := F_bounds_five hx
  constructor <;> linarith only [hl, hu]

end Article169.M59
