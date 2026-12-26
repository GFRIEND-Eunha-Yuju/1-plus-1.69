import Article169.Selberg

/-! Rounded sieve parameters and their endpoint costs. -/
noncomputable section
set_option autoImplicit false
namespace Article169.K14
open Real

def z (N : ℕ) : ℕ := ⌈(N : ℝ) ^ (1/100 : ℝ)⌉₊
def D (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (3/25 : ℝ)⌋₊

variable {N : ℕ}

private theorem cast_pos (hn : threshold ≤ N) : (0 : ℝ) < N := by
  exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))

private theorem three_le_power (hn : threshold ≤ N) :
    (3 : ℝ) ≤ (N : ℝ) ^ (1/100 : ℝ) := by
  rw [rpow_def_of_pos (cast_pos hn)]
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [Sector.at_tower hn]

theorem three_le_z (hn : threshold ≤ N) : 3 ≤ z N := by
  have h : (3 : ℝ) ≤ z N := (three_le_power hn).trans (Nat.le_ceil _)
  exact_mod_cast h

/-- Rounding the cutoff up costs at most one in its logarithm. -/
theorem log_z (hn : threshold ≤ N) :
    0.01 * log N ≤ log (z N) ∧ log (z N) ≤ 0.01 * log N + 1 := by
  have hN := cast_pos hn
  have hx := rpow_pos_of_pos hN (1/100 : ℝ)
  have hl := log_le_log hx (Nat.le_ceil _)
  have hu : (z N : ℝ) ≤ 2 * (N : ℝ) ^ (1/100 : ℝ) := by
    unfold z
    linarith only [Nat.ceil_lt_add_one hx.le, three_le_power hn]
  have hz : (0 : ℝ) < z N := hx.trans_le (Nat.le_ceil _)
  have hh := log_le_log hz hu
  rw [log_mul (by norm_num) hx.ne', log_rpow hN] at hh
  rw [log_rpow hN] at hl
  unfold z at hh ⊢
  constructor
  · linarith only [hl]
  · linarith only [hh, log_two_lt_d9]

theorem two_le_D (hn : threshold ≤ N) : 2 ≤ D N := by
  apply Nat.le_floor
  rw [Nat.cast_ofNat, rpow_def_of_pos (cast_pos hn)]
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [Sector.at_tower hn]

theorem D_le (N : ℕ) : (D N : ℝ) ≤ (N : ℝ) ^ (3/25 : ℝ) :=
  Nat.floor_le (rpow_nonneg (Nat.cast_nonneg N) _)

theorem log_D_lower (hn : threshold ≤ N) : 0.11 * log N ≤ log (D N) := by
  have hd : (2 : ℝ) ≤ D N := by exact_mod_cast two_le_D hn
  have hp : (0 : ℝ) < D N := lt_of_lt_of_le (by norm_num) hd
  have hu : (N : ℝ) ^ (3/25 : ℝ) ≤ 2 * D N := by
    unfold D at hd ⊢
    linarith only [Nat.lt_floor_add_one ((N : ℝ) ^ (3/25 : ℝ)), hd]
  have h := log_le_log (rpow_pos_of_pos (cast_pos hn) _) hu
  rw [log_rpow (cast_pos hn), log_mul (by norm_num) hp.ne'] at h
  linarith only [h, log_two_lt_d9, Sector.at_tower hn]

theorem quarter_le (hn : threshold ≤ N) :
    (N : ℝ) ^ (1/4 : ℝ) ≤ H N / 10^100 := by
  have hs : (1 : ℝ) ≤ Nat.sqrt N := by
    exact_mod_cast (Nat.le_sqrt.mpr ((by decide : 1 * 1 ≤ 2).trans (above hn)))
  exact (le_mul_of_one_le_left (by positivity) hs).trans (X06.sqrt_mul_quarter hn)

theorem z_le (hn : threshold ≤ N) : (z N : ℝ) ≤ H N / 10^100 := by
  refine le_trans ?_ (quarter_le hn)
  have hz : (0 : ℝ) < z N := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3)
    (by exact_mod_cast three_le_z hn)
  apply (log_le_log_iff hz (rpow_pos_of_pos (cast_pos hn) _)).mp
  rw [log_rpow (cast_pos hn)]
  linarith only [(log_z hn).2, Sector.at_tower hn]

end Article169.K14
