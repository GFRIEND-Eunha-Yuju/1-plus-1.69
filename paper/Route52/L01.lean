import Article169

/-! A lower bound for the reciprocal prime sum on a half-open power interval. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.L01
open Finset Real

variable {m n N : ℕ} {a b : ℝ}

private theorem shift_pos (hn : 2 ≤ n) : 0 < Window.B n + 3 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  linarith only [log_nonneg h, (Window.bracket hn).1]

/-- The shift absorbs both the logarithmic step and the change from p-1 to p. -/
private theorem step (hn : 2 ≤ n) :
    log (Window.B (n+1) + 3) - log (Window.B n + 3) ≤
      ∑ p ∈ (n+1).primesLE \ n.primesLE, 1 / (p : ℝ) := by
  have h0 := shift_pos hn
  have h1 := shift_pos (hn.trans (Nat.le_succ n))
  have hlog := log_le_sub_one_of_pos (div_pos h1 h0)
  rw [log_div h1.ne' h0.ne'] at hlog
  refine hlog.trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ h0, add_mul, one_mul]
  suffices h : Window.B (n+1) - Window.B n ≤
      (∑ p ∈ (n+1).primesLE \ n.primesLE, 1 / (p : ℝ)) * (Window.B n + 3) by
    linarith only [h]
  rw [Window.B, Window.B, ← sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.le_succ n)), sum_mul]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hu, hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpn : (p : ℝ) ≤ 2 * n := by exact_mod_cast (show p ≤ 2 * n by omega)
  have hl := log_le_log hp0 hpn
  rw [log_mul (by norm_num) hn0.ne'] at hl
  have hd := sub_pos.mpr hp1
  have hk : log p / ((p : ℝ) - 1) ≤ 1 :=
    (div_le_one hd).mpr (log_le_sub_one_of_pos hp0)
  change log p / ((p : ℝ) - 1) ≤ 1 / (p : ℝ) * (Window.B n + 3)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp0]
  have e : log p / ((p : ℝ) - 1) * p = log p + log p / ((p : ℝ) - 1) := by
    field_simp
    ring
  linarith only [e, hk, hl, (Window.bracket hn).1, log_two_lt_d9]

/-- Telescoping the shifted prime moment gives a finite logarithmic bound. -/
theorem log_shift_le (hm : 2 ≤ m) (hmn : m ≤ n) :
    log (Window.B n + 3) - log (Window.B m + 3) ≤
      ∑ p ∈ n.primesLE \ m.primesLE, 1 / (p : ℝ) := by
  rw [sum_sdiff_eq_sub (Nat.primesLE_mono hmn)]
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h := step (hm.trans hk)
    rw [sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.le_succ k))] at h
    linarith only [ih, h]

/-- Subtracting one from the ceiling enforces the strict upper endpoint,
including when the real power is itself an integer. -/
private theorem cut_bracket (hn : 1 < N) (ha : 2 ≤ a * log N) :
    2 ≤ Cut.z N a - 1 ∧
    a * log N ≤ Window.B (Cut.z N a - 1) + 3 ∧
    Window.B (Cut.z N a - 1) + 3 ≤ a * log N + 7.78 := by
  let k := Cut.z N a - 1
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx : (3 : ℝ) ≤ (N : ℝ) ^ a := by
    rw [rpow_def_of_pos hN]
    exact le_trans (by linarith only [ha]) (add_one_le_exp _)
  have hceil : (N : ℝ) ^ a ≤ Cut.z N a := Nat.le_ceil _
  have hz : 3 ≤ Cut.z N a := by exact_mod_cast hx.trans hceil
  have hk : 2 ≤ k := by unfold k; omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hupper : (k : ℝ) < (N : ℝ) ^ a :=
    Nat.lt_ceil.mp (show k < Cut.z N a by unfold k; omega)
  have hlower : (N : ℝ) ^ a ≤ 2 * k :=
    hceil.trans (by exact_mod_cast (show Cut.z N a ≤ 2 * k by unfold k; omega))
  have hu := log_le_log hk0 hupper.le
  have hl := log_le_log (rpow_pos_of_pos hN _) hlower
  rw [log_rpow hN] at hu
  rw [log_rpow hN, log_mul (by norm_num) hk0.ne'] at hl
  obtain ⟨h₁, h₂⟩ := Window.bracket hk
  change 2 ≤ k ∧ a * log N ≤ Window.B k + 3 ∧ Window.B k + 3 ≤ a * log N + 7.78
  exact ⟨hk, by linarith only [hl, h₁, log_two_lt_d9], by linarith only [hu, h₂]⟩

/-- Exact half-open endpoints for the difference of prime sets. -/
theorem mem_interval {p : ℕ} :
    p ∈ primes (Cut.z N b) \ primes (Cut.z N a) ↔
      p.Prime ∧ (N : ℝ) ^ a ≤ p ∧ (p : ℝ) < (N : ℝ) ^ b := by
  simp only [mem_sdiff, primes, mem_filter, mem_range, Cut.z, Nat.lt_ceil]
  exact ⟨fun ⟨⟨hu, hp⟩, hn⟩ => ⟨hp, not_lt.mp fun h => hn ⟨h, hp⟩, hu⟩,
    fun ⟨hp, hl, hu⟩ => ⟨⟨hu, hp⟩, fun h => hl.not_gt h.1⟩⟩

/-- The finite error depends only on the logarithmic height of the lower endpoint. -/
theorem reciprocal_log_explicit (hn : 1 < N) (ha : 2 ≤ a * log N) (hab : a ≤ b) :
    log (b / a) - 7.78 / (a * log N) ≤
      ∑ p ∈ primes (Cut.z N b) \ primes (Cut.z N a), 1 / (p : ℝ) := by
  have hN : (1 : ℝ) < N := by exact_mod_cast hn
  have hL := log_pos hN
  have hax : 0 < a * log N := by linarith only [ha]
  have ha0 := pos_of_mul_pos_left hax hL.le
  have hb0 := ha0.trans_le hab
  have hb := ha.trans (mul_le_mul_of_nonneg_right hab hL.le)
  obtain ⟨hm, _, hm'⟩ := cut_bracket hn ha
  have hn' := (cut_bracket hn hb).2.1
  have hmn : Cut.z N a - 1 ≤ Cut.z N b - 1 :=
    Nat.sub_le_sub_right (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)) 1
  rw [show primes (Cut.z N b) = (Cut.z N b - 1).primesLE from
      Nat.primesBelow_eq_primesLE_sub_one _,
    show primes (Cut.z N a) = (Cut.z N a - 1).primesLE from
      Nat.primesBelow_eq_primesLE_sub_one _]
  refine le_trans ?_ (log_shift_le hm hmn)
  have hl := log_le_log (shift_pos hm) hm'
  have hu := log_le_log (mul_pos hb0 hL) hn'
  have he := log_le_sub_one_of_pos (show 0 < (a * log N + 7.78) / (a * log N) by positivity)
  rw [log_div (by positivity) hax.ne', add_div, div_self hax.ne',
    log_mul ha0.ne' hL.ne'] at he
  rw [log_mul hb0.ne' hL.ne'] at hu
  rw [log_div hb0.ne' ha0.ne']
  linarith only [he, hl, hu]

/-- The tower threshold makes the error uniform for all b at least a. -/
theorem reciprocal_log_sharp (hn : threshold ≤ N) (ha : 0.08 ≤ a) (hab : a ≤ b) :
    log (b / a) - 1 / 10^238 ≤
      ∑ p ∈ primes (Cut.z N b) \ primes (Cut.z N a), 1 / (p : ℝ) := by
  have hl := K15.huge hn
  have hL : 0 ≤ log N := le_trans (by positivity) hl
  have hax : 8 * 10^238 ≤ a * log N := by
    linarith only [hl, mul_le_mul_of_nonneg_right ha hL]
  have hp : 0 < a * log N := lt_of_lt_of_le (by norm_num) hax
  refine le_trans (sub_le_sub_left ?_ _) (reciprocal_log_explicit (above hn)
    (le_trans (by norm_num) hax) hab)
  rw [div_le_div_iff₀ hp (by positivity)]
  linarith only [hax]

/-- Logarithmic lower bound with error at most one part in ten billion. -/
theorem reciprocal_log_lower (hn : threshold ≤ N) (ha : 0.08 ≤ a) (hab : a ≤ b) :
    log (b / a) - 1 / 10^10 ≤
      ∑ p ∈ primes (Cut.z N b) \ primes (Cut.z N a), 1 / (p : ℝ) :=
  (sub_le_sub_left (by norm_num : (1 : ℝ) / 10^238 ≤ 1 / 10^10) _).trans
    (reciprocal_log_sharp hn ha hab)

/-- A rational lower bound without a logarithm of the exponent ratio. -/
theorem reciprocal_linear_lower (hn : threshold ≤ N) (ha : 0.08 ≤ a) (hab : a ≤ b) :
    (b - a) / b - 1 / 10^12 ≤
      ∑ p ∈ primes (Cut.z N b) \ primes (Cut.z N a), 1 / (p : ℝ) := by
  have ha0 : 0 < a := by linarith only [ha]
  have hb0 := ha0.trans_le hab
  have h := log_le_sub_one_of_pos (div_pos ha0 hb0)
  rw [log_div ha0.ne' hb0.ne'] at h
  refine le_trans (sub_le_sub ?_ (by norm_num)) (reciprocal_log_sharp hn ha hab)
  rw [sub_div, div_self hb0.ne', log_div hb0.ne' ha0.ne']
  linarith only [h]

end Article169.L01
