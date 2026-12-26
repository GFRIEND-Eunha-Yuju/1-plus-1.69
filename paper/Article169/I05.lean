import Article169.Separated

/-! Integer truncation bounds for the early and late sieve levels. -/

namespace Article169.I05
open Separated Thin Finset

variable {N q D : ℕ}

private theorem N_pos (hn : threshold ≤ N) : 0 < N :=
  lt_of_lt_of_le (by decide : 0 < 2) (above hn)

theorem radius_pos (hn : threshold ≤ N) : 1 ≤ radius N :=
  Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast N_pos hn) (by norm_num))

/-- The ordinary level fits below the common integer limit. -/
theorem radius_level (hn : threshold ≤ N) :
    F12.level (Cut.low N) (radius N) ≤ limit N := by
  have hr : (radius N : ℝ) ≤ (N : ℝ) ^ (205 / 1000 : ℝ) := by
    rw [show (205 / 1000 : ℝ) = 0.205 by norm_num]
    exact Nat.floor_le (by positivity)
  apply Nat.le_floor
  exact (F12.ordinary_level (N_pos hn) hr).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast N_pos hn) (by norm_num))

/-- For positive q the adaptive radius is the largest permissible integer. -/
theorem le_adaptive_iff (hq : 0 < q) :
    D ≤ adaptive N q ↔ q * D ^ 2 ≤ limit N := by
  rw [adaptive, Nat.le_sqrt, Nat.le_div_iff_mul_le hq, sq, mul_comm q]

theorem adaptive_level (N q : ℕ) : q * (adaptive N q) ^ 2 ≤ limit N := by
  rw [adaptive, sq, mul_comm]
  exact (Nat.mul_le_mul_right q (Nat.sqrt_le _)).trans (Nat.div_mul_le_self _ _)

/-- Increasing a positive mark can only decrease the available radius. -/
theorem adaptive_antitone (N : ℕ) {q' : ℕ} (hq : 0 < q) (hle : q ≤ q') :
    adaptive N q' ≤ adaptive N q :=
  (le_adaptive_iff hq).mpr ((Nat.mul_le_mul_right _ hle).trans (adaptive_level N q'))

/-- Every late prime admits every integer radius up to the uniform power cutoff. -/
theorem le_adaptive (hn : threshold ≤ N) (hq : q ∈ latePrimes N)
    (hd : (D : ℝ) ≤ (N : ℝ) ^ (0.102 : ℝ)) : D ≤ adaptive N q := by
  obtain ⟨hlt, hp⟩ := mem_filter.mp (mem_sdiff.mp hq).1
  have hq' : q ≤ max 1 (highStart N - 1) :=
    le_max_of_le_right (Nat.le_sub_one_of_lt (mem_range.mp hlt))
  have hlevel : G12.level N D ≤ limit N := by
    apply Nat.le_floor
    exact (G12.level_bound (N_pos hn) hd).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast N_pos hn) (by norm_num))
  exact (le_adaptive_iff hp.pos).mpr ((Nat.mul_le_mul_right (D ^ 2) hq').trans hlevel)

theorem floor_le_adaptive (hn : threshold ≤ N) (hq : q ∈ latePrimes N) :
    ⌊(N : ℝ) ^ (0.102 : ℝ)⌋₊ ≤ adaptive N q :=
  le_adaptive hn hq (Nat.floor_le (by positivity))

theorem adaptive_pos (hn : threshold ≤ N) (hq : q ∈ latePrimes N) :
    1 ≤ adaptive N q :=
  le_trans (Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast N_pos hn) (by norm_num)))
    (floor_le_adaptive hn hq)

end Article169.I05
