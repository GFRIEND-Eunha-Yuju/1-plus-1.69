import Article169.Basic
import Article169.P05

set_option autoImplicit false

noncomputable section

open scoped Classical

namespace Article169.P15

theorem fee :
    (2 : ℝ) * 10 ^ (-5 : ℤ) + 1 / 10 ^ 6 +
      (3 / 10 ^ 7) / 18 * (7393281823 / 10 ^ 7) < 1 / 25000 := by
  norm_num

theorem prelog :
    ((66042479488916429880849833 / 700000000000000000000000 : ℝ) -
      6326261122411904740243015076585264978411 / 125000000000000000000000000000000000000 -
      1145352555484476613653 / 1000000000000000000000) / 18 - 1 / 25000 =
    37266458018213287132414810713903145151123 / 15750000000000000000000000000000000000000 := by
  norm_num

theorem rounded :
    (94.34639926988061 - 50.61008897929524 - 1.14535255548448 : ℝ) / 18 -
      1 / 25000 - 6.633776680679 * Real.log (500000 / 349999) > 3439258 / 10 ^ 12 := by
  have h := mul_lt_mul_of_pos_left Article169.P05.log_cap
    (by norm_num : (0 : ℝ) < 6.633776680679)
  refine lt_trans ?_ (sub_lt_sub_left h _)
  norm_num

end Article169.P15
