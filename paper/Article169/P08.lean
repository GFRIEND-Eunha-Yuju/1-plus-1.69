import Article169.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.P08

theorem exp_short : Real.exp (-(980 : ℝ) / 100) ≤ 55451599434 / 10^15 := by
  have h : (122140275816 / 10^11 : ℝ) ≤ Real.exp (1 / 5) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [show -(980 : ℝ) / 100 = -((49 : ℕ) * (1 / 5 : ℝ)) by norm_num,
    Real.exp_neg, Real.exp_nat_mul, ← one_div]
  refine le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by norm_num) h 49)) ?_
  norm_num

theorem exp_long : Real.exp (-(4600 : ℝ) / 100) ≤ 2 / 10^20 := by
  rw [show -(4600 : ℝ) / 100 = -((46 : ℕ) * (1 : ℝ)) by norm_num,
    Real.exp_neg, Real.exp_nat_mul, ← one_div]
  refine le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 46)) ?_
  norm_num

end Article169.P08
