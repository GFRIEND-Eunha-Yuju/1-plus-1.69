import Route54.U06

/-! Uniform bounds for the base correction of the upper sieve. -/
set_option autoImplicit false

namespace Article169.BL04
open Sift

variable {N : ℕ}

/-- The presieved upper density estimate is uniform in the choice of level. -/
theorem beta_small (hn : threshold ≤ N) (he : Even N) {c : ℝ} (hc : ordinary ≤ c)
    (D : ℝ) : |T04.beta true N c D| ≤ 2.9 / 10^10001 := by
  have hpos : 0 < c := lt_of_lt_of_le (by norm_num [ordinary]) hc
  refine (Ux06.beta_density hn hpos true D).trans ?_
  rw [div_eq_mul_one_div (2.9 : ℝ)]
  exact mul_le_mul_of_nonneg_left (T10.density_le hn he hc) (by norm_num)

/-- At the ordinary cutoff the base correction fits the allowance of two. -/
theorem beta (hn : threshold ≤ N) (he : Even N) (D : ℝ) :
    |T04.beta true N ordinary D| ≤ 2 := by
  refine (beta_small hn he le_rfl D).trans ?_
  have hp : (10 : ℝ)^1 ≤ 10^10001 :=
    pow_le_pow_right₀ (by norm_num) (by decide)
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp).trans (by norm_num)

end Article169.BL04
