import Article169.Cut

/-! Scalar estimates for the two sieve cutoffs. -/

set_option autoImplicit false
namespace Article169.R53

variable {α L A G C density q : ℝ}

/-- Eliminate the density and the full mass from the three scalar bounds. -/
theorem scalar (hα : 0 < α) (hL : 0 < L) (hA : 0 < A) (hC : 0 < C)
    (hq : 0 < q) (hd : 0 ≤ density) (hu : density * L ≤ 0.82 / α)
    (hl : 0.845 ≤ C * A * density^2) (hg : A * q ≤ G) :
    L^2 ≤ (0.82^2 / (0.845 * q * α^2)) * C * G := by
  have hs : (density * L * α)^2 ≤ (0.82 : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hα).mp hu) 2
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ = 0.845 * (L^2 * q * α^2) := by ring
    _ ≤ C * A * density^2 * (L^2 * q * α^2) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = (density * L * α)^2 * C * (A * q) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hs hC.le) hg
      (by positivity) (by positivity)

theorem low_constant :
    0.82^2 / (0.845 * 0.64 * Sift.ordinary^2) ≤ 170 := by
  norm_num [Sift.ordinary]

theorem high_constant :
    (0.82 : ℝ)^2 / (0.845 * 0.34 * 0.16^2) ≤ 93 := by
  norm_num

/-- The ordinary cutoff retaining at least 64 percent of the mass. -/
theorem low_bound (hL : 0 < L) (hA : 0 < A) (hC : 0 < C) (hd : 0 ≤ density)
    (hu : density * L ≤ 0.82 / Sift.ordinary) (hl : 0.845 ≤ C * A * density^2)
    (hg : A * 0.64 ≤ G) : L^2 ≤ 170 * C * G := by
  have hG : 0 ≤ G := le_trans (by positivity) hg
  exact (scalar (by norm_num [Sift.ordinary]) hL hA hC (by norm_num) hd hu hl hg).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right low_constant hC.le) hG)

/-- The higher cutoff retaining at least 34 percent of the mass. -/
theorem high_bound (hL : 0 < L) (hA : 0 < A) (hC : 0 < C) (hd : 0 ≤ density)
    (hu : density * L ≤ 0.82 / 0.16) (hl : 0.845 ≤ C * A * density^2)
    (hg : A * 0.34 ≤ G) : L^2 ≤ 93 * C * G := by
  have hG : 0 ≤ G := le_trans (by positivity) hg
  exact (scalar (by norm_num) hL hA hC (by norm_num) hd hu hl hg).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right high_constant hC.le) hG)

end Article169.R53
