import Route60.Pool60

/-! The logarithmic loss admissible at the printed tower threshold. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Article169.R64A17
open Real

/-- The endpoint for the real inequality, before taking the two floors. -/
def endpoint (x : ℝ) : ℝ := log x / (10000 * log (log x))

private theorem log_ratio {u v : ℝ} (hu : 0 < u) (hl : 1 ≤ log u) (h : u ≤ v) :
    u * log v ≤ v * log u := by
  have h₁ := log_le_sub_one_of_pos (div_pos (hu.trans_le h) hu)
  rw [log_div (hu.trans_le h).ne' hu.ne', le_sub_iff_add_le, le_div_iff₀ hu] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)
  linarith only [h₁, h₂]

theorem endpoint_mono {x y : ℝ} (hx : 0 < x) (hl : 3 ≤ log x) (hxy : x ≤ y) :
    endpoint x ≤ endpoint y := by
  have hp : 0 < log x := by linarith
  have h := log_le_log hx hxy
  have h₁ : 1 ≤ log (log x) :=
    (le_log_iff_exp_le hp).mpr (exp_one_lt_three.le.trans hl)
  have h₂ : 0 < log (log y) :=
    zero_lt_one.trans_le (h₁.trans (log_le_log hp h))
  have h₃ := zero_lt_one.trans_le h₁
  unfold endpoint
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [log_ratio hp h₁ h]

theorem real_level_iff {x B : ℝ} (hx : 0 < x) (hl : 3 ≤ log x) :
    x ^ (0.4999 : ℝ) ≤ Real.sqrt x / log x ^ B ↔ B ≤ endpoint x := by
  have hp : 0 < log x := by linarith
  have hll : 0 < log (log x) := log_pos (by linarith)
  unfold endpoint
  rw [sqrt_eq_rpow, ← log_le_log_iff (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_rpow hx, log_rpow hx,
    log_rpow hp, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h]

private theorem threshold_pos : 0 < (threshold : ℝ) := by
  exact_mod_cast (show 0 < threshold from lt_of_lt_of_le (by decide : 0 < 2)
    (above le_rfl))

private theorem threshold_log : 3 ≤ log threshold :=
  (by norm_num : (3 : ℝ) ≤ 4600).trans tower_facts.2.2.1.le

/-- Sharp for the inequality without floors, simultaneously at all integers from T on. -/
theorem uniform_real_iff (B : ℝ) :
    (∀ N : ℕ, threshold ≤ N →
      (N : ℝ) ^ (0.4999 : ℝ) ≤ Real.sqrt N / log N ^ B) ↔ B ≤ endpoint threshold := by
  constructor
  · exact fun h ↦ (real_level_iff threshold_pos threshold_log).mp (h threshold le_rfl)
  intro hb N hn
  have h : (threshold : ℝ) ≤ N := Nat.cast_le.mpr hn
  exact (real_level_iff (threshold_pos.trans_le h)
    (threshold_log.trans (log_le_log threshold_pos h))).mpr
      (hb.trans (endpoint_mono threshold_pos threshold_log h))

/-- This is the unfolded R63Q12.LevelBound B threshold. -/
theorem level_bound {B : ℝ} (hb : B ≤ endpoint threshold) :
    ∀ N : ℕ, threshold ≤ N →
      Wider51.capN N ≤ ⌊Real.sqrt N / Real.log N ^ B⌋₊ := by
  intro N hn
  exact Nat.floor_mono ((uniform_real_iff B).mpr hb N hn)

private theorem tower_log (j : ℕ) :
    log (E (j + 1) 14000) = (E j 14000 : ℝ) * log 10 := by
  rw [E_step j, Nat.cast_pow, Nat.cast_ofNat, log_pow]

private theorem log_t : log threshold = (E 6 14000 : ℝ) * log 10 :=
  tower_log 6

private theorem log_ten : 2 < log 10 := by
  apply (lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 10)).mpr
  rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
  nlinarith [exp_one_lt_three, exp_pos 1]

private theorem tower_pos (j : ℕ) : 0 < (E j 14000 : ℝ) := by
  have h : E 0 14000 ≤ E j 14000 :=
    (P20.steps 14000 (by decide)).monotone (Nat.zero_le j)
  exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 14000) h)

private theorem log_log_t :
    log (log threshold) = (E 5 14000 : ℝ) * log 10 + log (log 10) := by
  have h := tower_pos 6
  rw [log_t, log_mul h.ne' (by linarith [log_ten] : log 10 ≠ 0), tower_log 5]

/-- A log-free sufficient range, with a denominator only one tower unit above E₅. -/
theorem tower_level {B : ℝ}
    (hb : B ≤ (E 6 14000 : ℝ) / (10000 * ((E 5 14000 : ℝ) + 1))) :
    ∀ N : ℕ, threshold ≤ N →
      Wider51.capN N ≤ ⌊Real.sqrt N / Real.log N ^ B⌋₊ := by
  apply level_bound
  refine hb.trans ?_
  have hp : 0 < log (log threshold) := log_pos (by linarith [threshold_log])
  have ht : 0 < log 10 := by linarith [log_ten]
  unfold endpoint
  rw [div_le_div_iff₀ (by positivity) (by positivity), log_log_t, log_t]
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ht)
    (Nat.cast_nonneg (E 6 14000) : (0 : ℝ) ≤ _)
  linarith only [h, (Nat.cast_nonneg (E 6 14000) : (0 : ℝ) ≤ _)]

/-- At T itself the two floors can save strictly less than log 2 in the logged budget. -/
theorem floor_budget {B : ℝ}
    (hb : Wider51.capN threshold ≤ ⌊Real.sqrt threshold / Real.log threshold ^ B⌋₊) :
    B * log (log threshold) < 0.0001 * log threshold + log 2 := by
  have ht : 1 ≤ (threshold : ℝ) := by
    exact_mod_cast (show 1 ≤ threshold from le_trans (by decide : 1 ≤ 2) (above le_rfl))
  have hl : 0 < log threshold := by linarith [threshold_log]
  have ha : 1 ≤ Wider51.capN threshold :=
    Nat.le_floor (by rw [Nat.cast_one]; exact one_le_rpow ht (by norm_num))
  have hc : 1 ≤ (Wider51.capN threshold : ℝ) := by exact_mod_cast ha
  have hr : (Wider51.capN threshold : ℝ) ≤ Real.sqrt threshold / log threshold ^ B :=
    (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))
  have hf : (threshold : ℝ) ^ (0.4999 : ℝ) < 2 * (Real.sqrt threshold / log threshold ^ B) := by
    have hf : (threshold : ℝ) ^ (0.4999 : ℝ) < (Wider51.capN threshold : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith only [hf, hc, hr]
  have hpos := threshold_pos
  rw [sqrt_eq_rpow, ← log_lt_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity), log_div (by positivity) (by positivity),
    log_rpow hpos, log_rpow hpos, log_rpow hl] at hf
  linarith only [hf]

/-- Even after flooring, increasing the log-free bound by the factor (E₅+1)/E₅
already fails at the very first integer. -/
theorem tower_ceiling {B : ℝ}
    (hb : Wider51.capN threshold ≤ ⌊Real.sqrt threshold / Real.log threshold ^ B⌋₊) :
    B < (E 6 14000 : ℝ) / (10000 * (E 5 14000 : ℝ)) := by
  have h₅ := tower_pos 5
  have ht : 0 < log 10 := by linarith [log_ten]
  have hc := log_lt_log (by norm_num : (0 : ℝ) < 2) log_ten
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h : B * ((E 5 14000 : ℝ) * log 10) < 0.0001 * log threshold := by
    rcases le_total 1 B with hB | hB
    · have hf := floor_budget hb
      rw [log_log_t] at hf
      have hle := le_mul_of_one_le_left (h₂.trans hc).le hB
      linarith only [hf, hle, hc]
    · have hL := Sector.at_tower (le_refl threshold)
      have hlog := log_le_log (show 0 < log threshold by linarith only [threshold_log])
        (show log threshold ≤ 1 + log threshold by linarith)
      have hle := mul_le_mul_of_nonneg_right hB (mul_pos h₅ ht).le
      linarith only [hle, hL, Sector.log_cut hL, hlog, log_log_t, hc, h₂]
  rw [log_t] at h
  apply (lt_div_iff₀ (by positivity)).mpr
  apply (mul_lt_mul_iff_left₀ ht).mp
  linarith only [h]

private theorem cast_step (j : ℕ) :
    (E (j + 1) 14000 : ℝ) = 10 ^ E j 14000 := by
  rw [E_step j, Nat.cast_pow, Nat.cast_ofNat]

private theorem shift_power (k j : ℕ) :
    (10 : ℝ)^k * (10^j * (E 5 14000 : ℝ)) = 10^(k + j + E 4 14000) := by
  rw [cast_step 4, pow_add, pow_add, mul_assoc]

private theorem exponent_gap : E 4 14000 + 5 ≤ E 5 14000 := by
  have aux (m : ℕ) (hm : 1 ≤ m) : m + 5 ≤ 10^m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ]; omega
  rw [E_step 4]
  exact aux _ (Nat.cast_pos (α := ℝ) |>.mp (tower_pos 4))

/-- Exact classification for powers of ten, including both floors. -/
theorem decade_iff (k : ℕ) :
    (∀ N : ℕ, threshold ≤ N →
      Wider51.capN N ≤ ⌊Real.sqrt N / Real.log N ^ ((10 : ℝ)^k)⌋₊) ↔
      k ≤ E 5 14000 - (E 4 14000 + 5) := by
  have hp := tower_pos 5
  have hg := exponent_gap
  constructor
  · intro h
    have hlt := tower_ceiling (h threshold le_rfl)
    rw [lt_div_iff₀ (by positivity), show (10000 : ℝ) = 10^4 by norm_num,
      shift_power, cast_step 5] at hlt
    generalize E 4 14000 = a, E 5 14000 = b at hg hlt ⊢
    have hs : k + 4 + a < b := by
      apply lt_of_not_ge
      intro hge
      exact (not_le_of_gt hlt) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hge)
    omega
  intro hk
  apply tower_level
  rw [le_div_iff₀ (by positivity)]
  have h₅ : 1 ≤ (E 5 14000 : ℝ) := by
    exact_mod_cast (show 1 ≤ E 5 14000 from Nat.cast_pos (α := ℝ) |>.mp hp)
  have hs : 10000 * ((E 5 14000 : ℝ) + 1) ≤ 10^5 * (E 5 14000 : ℝ) := by
    linarith only [h₅]
  refine (mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 10^k)).trans ?_
  rw [shift_power, cast_step 5]
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by omega)

#print axioms decade_iff
#print axioms tower_ceiling
#print axioms uniform_real_iff
#print axioms level_bound
#print axioms tower_level
#print axioms floor_budget
end Article169.R64A17
