import Article169

/-! Uniform lower bounds for the lengths of the ordered rank-three rows. -/
noncomputable section
set_option autoImplicit false

namespace Article169.L02
open Finset Real Thin

variable {N r q : ℕ}

/-- The exponent gap pays for three losses of size at most `N ^ 0.99999`. -/
private theorem power_gap (hn : threshold ≤ N) :
    300000 * (N : ℝ) ^ (0.99999 : ℝ) ≤ N := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  apply (log_le_log_iff (by positivity) hN).mp
  rw [log_mul (by norm_num) (by positivity), log_rpow hN]
  linarith only [Sector.at_tower hn, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 300000)]

/-- Rounding the top endpoint down costs less than one full step of the slope.
This estimate also holds when the natural subtraction gives an empty row. -/
private theorem endpoint (N b : ℕ) (hr : 0 < r) (hq : 0 < q) :
    N < (G18.topS N r q b - q + q + 1) * (r * q) + b := by
  have h : N - b < (G18.topS N r q b + 1) * (r * q) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos hr hq)).mp (Nat.lt_succ_self _)
  have hu : G18.topS N r q b + 1 ≤ G18.topS N r q b - q + q + 1 := by omega
  have h' := h.trans_le (Nat.mul_le_mul_right (r * q) hu)
  omega

/-- A uniform lower bound, with no primality or ordering assumptions. -/
theorem row_length_lower (hn : threshold ≤ N) (hr : 0 < r) (hq : 0 < q)
    (hsize : (r : ℝ) * (q : ℝ) ^ 2 ≤ (N : ℝ) ^ (0.99999 : ℝ)) :
    0.99999 * (N : ℝ) / ((r : ℝ) * q) ≤
      ((G18.topS N r q (highStart N) - q : ℕ) : ℝ) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)
  have hb := (F20.thin_level hn).trans
    (rpow_le_rpow_of_exponent_le hN (by norm_num : (0.498 : ℝ) ≤ 0.99999))
  have hs : (r : ℝ) * q ≤ (r : ℝ) * (q : ℝ) ^ 2 := by
    rw [sq, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hq)
  have he : (N : ℝ) < (((G18.topS N r q (highStart N) - q : ℕ) : ℝ) + q + 1) *
      ((r : ℝ) * q) + highStart N := by
    exact_mod_cast endpoint N (highStart N) hr hq
  rw [div_le_iff₀ (by positivity)]
  linarith only [he, hs, hsize, hb, power_gap hn]

/-- The lower bound leaves room for the first possible integer after `q`. -/
theorem lt_topS (hn : threshold ≤ N) (hr : 0 < r) (hq : 0 < q)
    (hsize : (r : ℝ) * (q : ℝ) ^ 2 ≤ (N : ℝ) ^ (0.99999 : ℝ)) :
    q < G18.topS N r q (highStart N) := by
  have hN : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have h := lt_of_lt_of_le (by positivity) (row_length_lower hn hr hq hsize)
  exact Nat.lt_of_sub_pos (by exact_mod_cast h)

private theorem middle_data (hn : threshold ≤ N) (hr : 0 < r) (hq : q.Prime)
    (hsize : (r : ℝ) * (q : ℝ) ^ 2 ≤ (N : ℝ) ^ (0.99999 : ℝ)) :
    q ∈ primes N ∧ r * q * q < N := by
  have hp := Nat.mul_pos hr hq.pos
  have h := (Nat.le_div_iff_mul_le hp).mp (Nat.succ_le_of_lt (lt_topS hn hr hq.pos hsize))
  rw [Nat.succ_mul, mul_comm q] at h
  have hlt : r * q * q < N := by omega
  have hqN := (Nat.le_mul_of_pos_left q hp).trans_lt hlt
  exact ⟨mem_filter.mpr ⟨mem_range.mpr hqN, hq⟩, hlt⟩

/-- Late first prime and a middle prime at or above the inclusive high cutoff. -/
theorem mem_rows (hn : threshold ≤ N) (hr : r ∈ latePrimes N) (hq : q.Prime)
    (hhigh : highStart N ≤ q) (hsize : (r : ℝ) * (q : ℝ) ^ 2 ≤ (N : ℝ) ^ (0.99999 : ℝ)) :
    q ∈ G18.rows N r (highStart N) := by
  have hr0 := (F18.mem_late.mp hr).1.pos
  obtain ⟨hp, hlt⟩ := middle_data hn hr0 hq hsize
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hhigh, hlt⟩, lt_topS hn hr0 hq.pos hsize⟩

/-- With an outer first prime the middle prime must be strictly larger. -/
theorem mem_middle (hn : threshold ≤ N) (hr : r ∈ G14.outer N) (hq : q.Prime)
    (hrq : r < q) (hsize : (r : ℝ) * (q : ℝ) ^ 2 ≤ (N : ℝ) ^ (0.99999 : ℝ)) :
    q ∈ G14.middle N r := by
  have hr0 := (mem_filter.mp (mem_filter.mp hr).1).2.pos
  obtain ⟨hp, hlt⟩ := middle_data hn hr0 hq hsize
  exact mem_filter.mpr ⟨hp, hrq, hlt⟩

end Article169.L02
