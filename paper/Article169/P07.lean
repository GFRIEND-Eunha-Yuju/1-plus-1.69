import Article169.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.P07

theorem triangular : (10849562275 : ℝ) / 10^12 <
    (11.2273 - 9.03054 - 2.16659 - 0.025 * 980^2 * Real.exp (3.01 - 0.020*980) -
      0.00325 - 0.00306 - 0.00066 - 0.000003 - 0.0000001) / 2 := by
  have hbase : (1.67940153366 : ℝ) ≤ Real.exp 0.5184375 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 11)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hpos : (16030440.4 : ℝ) ≤ Real.exp 16.59 := by
    rw [show (16.59 : ℝ) = (32 : ℕ) * (0.5184375 : ℝ) by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hbase 32)
  have hneg : Real.exp (3.01 - 0.020 * 980) ≤ (16030440.4 : ℝ)⁻¹ := by
    rw [show (3.01 - 0.020 * 980 : ℝ) = -16.59 by norm_num, Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hpos
  linarith only [hneg]

end Article169.P07
