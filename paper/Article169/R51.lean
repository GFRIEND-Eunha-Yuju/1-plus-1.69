import Article169.Cut

/-! Uniform bounds for the rounded power cutoff. -/

set_option autoImplicit false
namespace Article169.R51
open Real

variable {N : ℕ} {b : ℝ}

private theorem one_le_N (hn : threshold ≤ N) : (1 : ℝ) ≤ N := by
  exact_mod_cast (le_trans (by decide : 1 ≤ 2) (above hn))

/-- The smallest allowed exponent already gives a cutoff of at least three. -/
theorem three_le_z (hn : threshold ≤ N) (hb : 0.01 ≤ b) : 3 ≤ Cut.z N b := by
  have he : (1 / 100 : ℝ) ≤ b := by linarith only [hb]
  exact (K14.three_le_z hn).trans
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le (one_le_N hn) he))

/-- Taking the ceiling adds at most one to the logarithm. -/
theorem log_z (hn : threshold ≤ N) (hb : 0.01 ≤ b) :
    b * log N ≤ log (Cut.z N b) ∧ log (Cut.z N b) ≤ b * log N + 1 := by
  have hN := one_le_N hn
  have hpos := zero_lt_one.trans_le hN
  have hx : (1 : ℝ) ≤ (N : ℝ) ^ b := one_le_rpow hN (by linarith only [hb])
  have hx0 := zero_lt_one.trans_le hx
  have hlo : (N : ℝ) ^ b ≤ Cut.z N b := Nat.le_ceil _
  have hhi : (Cut.z N b : ℝ) ≤ 2 * (N : ℝ) ^ b := by
    unfold Cut.z
    linarith only [Nat.ceil_lt_add_one hx0.le, hx]
  have hl := log_le_log hx0 hlo
  have hu := log_le_log (hx0.trans_le hlo) hhi
  rw [log_rpow hpos] at hl
  rw [log_mul (by norm_num) hx0.ne', log_rpow hpos] at hu
  exact ⟨hl, by linarith only [hu, log_two_lt_d9]⟩

/-- The gap to the quarter power absorbs rounding throughout the interval. -/
theorem z_le (hn : threshold ≤ N) (hb : 0.01 ≤ b) (hb' : b ≤ 0.2) :
    (Cut.z N b : ℝ) ≤ H N / 10^100 := by
  have hN := one_le_N hn
  have hpos := zero_lt_one.trans_le hN
  have hz : (0 : ℝ) < Cut.z N b := (rpow_pos_of_pos hpos b).trans_le (Nat.le_ceil _)
  refine le_trans ?_ (K14.quarter_le hn)
  apply (log_le_log_iff hz (rpow_pos_of_pos hpos _)).mp
  rw [log_rpow hpos]
  linarith only [(log_z hn hb).2, mul_le_mul_of_nonneg_right hb' (log_nonneg hN),
    Sector.at_tower hn]

end Article169.R51
