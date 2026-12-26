import Article169.Selberg

/-! Integer endpoints of the prime interval in the Selberg estimate. -/
noncomputable section
set_option autoImplicit false
namespace Article169.Z15

def top (N : ℕ) := ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊
def bot (N : ℕ) := ⌊(N : ℝ) ^ (1647 / 4000 : ℝ)⌋₊

variable {N : ℕ}

private theorem one_lt_cast (hn : threshold ≤ N) : (1 : ℝ) < N := by
  exact_mod_cast (show 1 < N from above hn)

theorem two_le_bot (hn : threshold ≤ N) : 2 ≤ bot N := by
  apply Nat.le_floor
  rw [Nat.cast_ofNat, Real.rpow_def_of_pos (zero_lt_one.trans (one_lt_cast hn)),
    ← Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
  linarith only [Sector.at_tower hn, Real.log_two_lt_d9]

theorem bot_le_top (hn : threshold ≤ N) : bot N ≤ top N :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (one_lt_cast hn).le (by norm_num))

/-- For a positive integer floor the logarithm loses at most log 2. -/
private theorem log_floor_pow {a : ℝ} (hn : threshold ≤ N)
    (hf : 2 ≤ ⌊(N : ℝ) ^ a⌋₊) :
    a * Real.log N - 1 ≤ Real.log ⌊(N : ℝ) ^ a⌋₊ ∧
      Real.log ⌊(N : ℝ) ^ a⌋₊ ≤ a * Real.log N := by
  have hN := zero_lt_one.trans (one_lt_cast hn)
  have hx := Real.rpow_pos_of_pos hN a
  have ht : (2 : ℝ) ≤ ⌊(N : ℝ) ^ a⌋₊ := by exact_mod_cast hf
  have hp : (0 : ℝ) < ⌊(N : ℝ) ^ a⌋₊ := by linarith only [ht]
  rw [← Real.log_rpow hN a]
  refine ⟨?_, Real.log_le_log hp (Nat.floor_le hx.le)⟩
  have h : (N : ℝ) ^ a ≤ 2 * ⌊(N : ℝ) ^ a⌋₊ := by
    linarith only [Nat.lt_floor_add_one ((N : ℝ) ^ a), ht]
  have hl := Real.log_le_log hx h
  rw [Real.log_mul (by norm_num) hp.ne'] at hl
  linarith only [hl, Real.log_two_lt_d9]

theorem log_top_lower (hn : threshold ≤ N) :
    (49 / 100 : ℝ) * Real.log N - 1 ≤ Real.log (top N) :=
  (log_floor_pow (a := 49 / 100) hn ((two_le_bot hn).trans (bot_le_top hn))).1

theorem log_top_upper (hn : threshold ≤ N) :
    Real.log (top N) ≤ (49 / 100 : ℝ) * Real.log N :=
  (log_floor_pow (a := 49 / 100) hn ((two_le_bot hn).trans (bot_le_top hn))).2

theorem log_bot_upper (hn : threshold ≤ N) :
    Real.log (bot N) ≤ (1647 / 4000 : ℝ) * Real.log N :=
  (log_floor_pow (a := 1647 / 4000) hn (two_le_bot hn)).2

/-- The three logarithmic estimates with the decimal sector constants. -/
theorem log_bounds (hn : threshold ≤ N) :
    0.49 * Real.log N - 1 ≤ Real.log (top N) ∧
    Real.log (top N) ≤ 0.49 * Real.log N ∧
    Real.log (bot N) ≤ 0.41175 * Real.log N := by
  rw [show (0.49 : ℝ) = 49 / 100 by norm_num, show (0.41175 : ℝ) = 1647 / 4000 by norm_num]
  exact ⟨log_top_lower hn, log_top_upper hn, log_bot_upper hn⟩

/-- Removing the lower prime set makes the lower real endpoint strict. -/
theorem prime_interval (N : ℕ) :
    ∀ p ∈ (top N).primesLE \ (bot N).primesLE,
      (N : ℝ) ^ (1647 / 4000 : ℝ) < p ∧ (p : ℝ) ≤ (N : ℝ) ^ (49 / 100 : ℝ) := by
  intro p hp
  obtain ⟨ht, hb⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp ht
  refine ⟨lt_of_not_ge (fun h => hb (Nat.mem_primesLE.mpr ⟨Nat.le_floor h, hprime⟩)), ?_⟩
  exact (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg N) (49 / 100 : ℝ))).mp hle

theorem prime_bounds_rat (hn : threshold ≤ N) :
    ∀ p ∈ (top N).primesLE \ (bot N).primesLE,
      0.41175 * Real.log N < Real.log p ∧ (p : ℝ) ≤ (N : ℝ) ^ (49 / 100 : ℝ) := by
  intro p hp
  obtain ⟨hl, hu⟩ := prime_interval N p hp
  have hN := zero_lt_one.trans (one_lt_cast hn)
  have h := Real.log_lt_log (Real.rpow_pos_of_pos hN _) hl
  rw [Real.log_rpow hN, show (1647 / 4000 : ℝ) = 0.41175 by norm_num] at h
  exact ⟨h, hu⟩

/-- Both exponents in decimal form for direct use with the sector cutoffs. -/
theorem prime_bounds (hn : threshold ≤ N) :
    ∀ p ∈ (top N).primesLE \ (bot N).primesLE,
      0.41175 * Real.log N < Real.log p ∧ (p : ℝ) ≤ (N : ℝ) ^ (0.49 : ℝ) := by
  rw [show (0.49 : ℝ) = 49 / 100 by norm_num]
  exact prime_bounds_rat hn

end Article169.Z15
