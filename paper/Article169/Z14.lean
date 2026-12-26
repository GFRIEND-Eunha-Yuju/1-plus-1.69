import Article169.Selberg

/-! Lower bounds for the lengths of Selberg rows below the square root. -/
set_option autoImplicit false
namespace Article169.Z14

variable {N r : ℕ}

private theorem square_bound (hn : threshold ≤ N) (hp : r.Prime)
    (hu : (r : ℝ) ≤ (N : ℝ) ^ (49/100 : ℝ)) :
    r ^ 2 < N ∧ 20 * r ^ 2 ≤ N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le
    (by decide : 0 < 2) (above hn))
  have hr : (0 : ℝ) < r := by exact_mod_cast hp.pos
  have hlog := Real.log_le_log hr hu
  rw [Real.log_rpow hN] at hlog
  have h : (20 : ℝ) * (r : ℝ) ^ 2 ≤ N := by
    apply (Real.log_le_log_iff (by positivity) hN).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
    linarith only [hlog, Sector.at_tower hn,
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20)]
  have hs : 20 * r ^ 2 ≤ N := by exact_mod_cast h
  have hpos := pow_pos hp.pos 2
  exact ⟨by omega, hs⟩

/-- The lower endpoint and the remainder in integer division together cost at most a tenth. -/
theorem length_lower (hn : threshold ≤ N) (hr : r ∈ primes N)
    (hu : (r : ℝ) ≤ (N : ℝ) ^ (49/100 : ℝ)) :
    r ^ 2 < N ∧ (9 : ℝ) / 10 * (N : ℝ) / r ≤ ((N / r - r : ℕ) : ℝ) := by
  have hp : r.Prime := (Finset.mem_filter.mp hr).2
  obtain ⟨hs, h20⟩ := square_bound hn hp hu
  refine ⟨hs, ?_⟩
  have hdiv : r ≤ N / r := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa only [sq] using hs.le)
  have he : (N / r - r) * r + r ^ 2 + N % r = N := by
    rw [sq, ← Nat.add_mul, Nat.sub_add_cancel hdiv, Nat.mul_comm (N / r), Nat.div_add_mod]
  have hm : N % r < r ^ 2 := (Nat.mod_lt N hp.pos).trans_le
    (by rw [sq]; exact Nat.le_mul_of_pos_right r hp.pos)
  have hnat : 9 * N ≤ 10 * ((N / r - r) * r) := by omega
  have hreal : (9 : ℝ) * N ≤ 10 * (((N / r - r : ℕ) : ℝ) * r) := by exact_mod_cast hnat
  apply (div_le_iff₀ (by exact_mod_cast hp.pos : (0 : ℝ) < r)).mpr
  linarith only [hreal]

/-- Every prime in the specified half-open interval occurs in the strict row sum. -/
theorem mem_rows (hn : threshold ≤ N) (hp : r.Prime)
    (hl : (N : ℝ) ^ (0.41175 : ℝ) < r) (hu : (r : ℝ) ≤ (N : ℝ) ^ (49/100 : ℝ)) :
    r ∈ U15.rows N := by
  have hs := (square_bound hn hp hu).1
  have hr : r < N := lt_of_le_of_lt (by rw [sq]; exact Nat.le_mul_of_pos_right r hp.pos) hs
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.pos.trans hr
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hN _) hl
  rw [Real.log_rpow hN] at hlog
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hp⟩, hlog⟩, hs⟩

end Article169.Z14
