import R70A12

/-! Scale for the first-band cubic bound. The logarithmic cutoff and mass
argument are those of R66A09. They are combined with R70A12.density
before the final rational rounding. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Triples74
open Real Sift
open private Article169.BL01.split_mass from Route55.L01
variable {N : ℕ}

private theorem cutoff (hn : threshold ≤ N) :
    0.99999999999999999 * log N ≤ log ((N : ℝ) / (log N)^2) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have h := log_le_sub_one_of_pos (show 0 < log N / 1000000000000000000 by positivity)
  rw [log_div hl.ne' (by norm_num)] at h
  rw [log_div hN.ne' (by positivity), log_pow, Nat.cast_ofNat]
  linarith only [h, K15.huge hn, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000000000000000000)]

/-- Explicit upper bound from the project threshold onward. -/
private theorem mass_le (hn : threshold ≤ N) :
    T09.X N ≤ 1.0000000000000001 * (N : ℝ) / log N := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hm : ((N - 2 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le _ _)
  rw [BL01.mass_eq]
  refine (Article169.BL01.split_mass (N - 2) (by positivity) (by positivity) (cutoff hn)).trans ?_
  calc
    _ ≤ (N : ℝ) / (log N)^2 * 2 + N * (1 / (0.99999999999999999 * log N)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (by positivity))
    _ = (N : ℝ) / log N * (2 / log N + 1 / 0.99999999999999999) := by
      field_simp
    _ ≤ (N : ℝ) / log N * 1.0000000000000001 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ht : 2 / log N ≤ 0.00000000000000005 :=
        (div_le_iff₀ hl).mpr (by linarith only [K15.huge hn])
      linarith only [ht]
    _ = _ := by ring

theorem scale (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N ordinary) ≤ 12.9023394390240012902339439024 * H N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  refine ((mul_le_mul_of_nonneg_left (R70A12.density hn he) (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (mass_le hn) (by positivity))).trans ?_
  unfold H
  exact le_of_eq (by ring)

#print axioms scale
end Article169.Triples74
