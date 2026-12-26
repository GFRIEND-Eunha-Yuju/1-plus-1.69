import Article169

/-! Lower bounds for the reciprocal prime sum between two strict power cutoffs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical

namespace Article169.L19
open Finset Real

variable {m n N : ℕ} {a b : ℝ}

/-- The shift lets each prime pay for the increment of the logarithm. -/
private def mass (n : ℕ) : ℝ :=
  (∑ p ∈ primes n, log p / ((p : ℝ) - 1)) + 3

private theorem bracket (hn : 3 ≤ n) :
    log n + 1 ≤ mass n ∧ mass n ≤ log (n - 1 : ℕ) + 8 := by
  have hm : 2 ≤ n - 1 := by omega
  have hp : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hd : (n : ℝ) ≤ 2 * (n - 1 : ℕ) := by
    exact_mod_cast (show n ≤ 2 * (n - 1) by omega)
  have hl := log_le_log (by exact_mod_cast (show 0 < n by omega)) hd
  rw [log_mul (by norm_num) hp.ne'] at hl
  rw [mass, show primes n = (n - 1).primesLE from Nat.primesBelow_eq_primesLE_sub_one _]
  change log n + 1 ≤ Window.B (n - 1) + 3 ∧ Window.B (n - 1) + 3 ≤ _
  obtain ⟨hlow, hupp⟩ := Window.bracket hm
  constructor
  · linarith only [hlow, hl, log_two_lt_d9]
  · linarith only [hupp]

private theorem step (hn : 3 ≤ n) :
    log (mass (n+1)) - log (mass n) ≤
      (∑ p ∈ primes (n+1), 1 / (p : ℝ)) - ∑ p ∈ primes n, 1 / (p : ℝ) := by
  have add (f : ℕ → ℝ) : (∑ p ∈ primes (n+1), f p) =
      (∑ p ∈ primes n, f p) + (if n.Prime then f n else 0) := by
    simp only [primes, sum_filter, sum_range_succ]
  have hstep : mass (n+1) = mass n + (if n.Prime then log n / ((n : ℝ) - 1) else 0) := by
    unfold mass
    rw [add, add_right_comm]
  rw [hstep, add, add_sub_cancel_left]
  by_cases hp : n.Prime
  · rw [ite_eq_left hp, ite_eq_left hp]
    have h1 : (1 : ℝ) < n := by exact_mod_cast hp.one_lt
    have h0 := zero_lt_one.trans h1
    have hlog := log_pos h1
    have hmass := (bracket hn).1
    have hpos : 0 < mass n := by linarith only [hmass, hlog]
    have hinc : log n / ((n : ℝ) - 1) ≤ mass n / n := by
      refine le_trans ?_ (div_le_div_of_nonneg_right hmass h0.le)
      rw [div_le_div_iff₀ (sub_pos.mpr h1) h0]
      linarith only [log_le_sub_one_of_pos h0]
    have hnew := add_pos hpos (div_pos hlog (sub_pos.mpr h1))
    rw [← log_div hnew.ne' hpos.ne']
    refine (log_le_sub_one_of_pos (div_pos hnew hpos)).trans ?_
    rw [add_div, div_self hpos.ne', add_sub_cancel_left, div_le_iff₀ hpos, one_div,
      inv_mul_eq_div]
    exact hinc
  · simp [hp]

/-- Telescoping the logarithmic increments gives a finite interval bound. -/
theorem interval_lower (hm : 3 ≤ m) (hmn : m ≤ n) :
    log (log n + 1) - log (log (m - 1 : ℕ) + 8) ≤
      ∑ p ∈ primes n \ primes m, 1 / (p : ℝ) := by
  have hs : primes m ⊆ primes n := by
    intro p hp
    obtain ⟨h, h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h).trans_le hmn), h'⟩
  rw [sum_sdiff_eq_sub hs]
  have ht : log (mass n) - log (mass m) ≤
      (∑ p ∈ primes n, 1 / (p : ℝ)) - ∑ p ∈ primes m, 1 / (p : ℝ) := by
    clear hs
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hk ih => linarith only [ih, step (hm.trans hk)]
  have h0 : 0 < log m + 1 :=
    add_pos (log_pos (by exact_mod_cast (show 1 < m by omega))) zero_lt_one
  have h1 : 0 < log n + 1 :=
    add_pos (log_pos (by exact_mod_cast (show 1 < n by omega))) zero_lt_one
  exact le_trans (sub_le_sub (log_le_log h1 (bracket (hm.trans hmn)).1)
    (log_le_log (h0.trans_le (bracket hm).1) (bracket hm).2)) ht

/-- At strict power cutoffs only the lower endpoint contributes to the error. -/
theorem power_lower (hn : 1 < N) (ha : 0 < a) (hab : a ≤ b) (hm : 3 ≤ Cut.z N a) :
    log (b / a) - 8 / (a * log N) ≤
      ∑ p ∈ primes (Cut.z N b) \ primes (Cut.z N a), 1 / (p : ℝ) := by
  have hN : (1 : ℝ) < N := by exact_mod_cast hn
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  have hb := ha.trans_le hab
  have hx := mul_pos ha hL
  have hy := mul_pos hb hL
  have hmn : Cut.z N a ≤ Cut.z N b :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)
  refine le_trans ?_ (interval_lower hm hmn)
  have hu : log (b * log N) ≤ log (log (Cut.z N b) + 1) := by
    apply log_le_log hy
    rw [← log_rpow h0]
    exact (log_le_log (rpow_pos_of_pos h0 b) (Nat.le_ceil _)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hl : log (Cut.z N a - 1 : ℕ) ≤ a * log N := by
    rw [← log_rpow h0]
    exact log_le_log (by exact_mod_cast (show 0 < Cut.z N a - 1 by omega))
      (Nat.lt_ceil.mp (show Cut.z N a - 1 < Cut.z N a by omega)).le
  have hp : 0 < log (Cut.z N a - 1 : ℕ) + 8 := by
    have h := log_pos (by exact_mod_cast (show 1 < Cut.z N a - 1 by omega) :
      (1 : ℝ) < (Cut.z N a - 1 : ℕ))
    positivity
  have he : log (log (Cut.z N a - 1 : ℕ) + 8) - log (a * log N) ≤ 8 / (a * log N) := by
    rw [← log_div hp.ne' hx.ne']
    refine (log_le_sub_one_of_pos (div_pos hp hx)).trans ?_
    rw [add_div]
    linarith only [(div_le_one hx).mpr hl]
  rw [← mul_div_mul_right b a hL.ne', log_div hy.ne' hx.ne']
  linarith only [hu, he]

/-- The high prime tail has the claimed logarithmic mass for every exponent above the start. -/
theorem high_lower (hn : threshold ≤ N) (hb : 0.2945 ≤ b) :
    log (b / 0.2945) - 1 / 10^10 ≤
      ∑ q ∈ primes (Cut.z N b) \ primes (Thin.highStart N), 1 / (q : ℝ) := by
  have hL := Sector.at_tower hn
  have he : 8 / (0.2945 * log N) ≤ 1 / 10^10 := by
    rw [div_le_div_iff₀ (by linarith only [hL]) (by norm_num)]
    linarith only [hL]
  exact (sub_le_sub_left he _).trans
    (power_lower (above hn) (by norm_num) hb (R51.three_le_z hn (by norm_num)))

end Article169.L19
