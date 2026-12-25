import Article169.Basic
import Article169.P05

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.P14

/-- The strict lower bound for the signed coefficient at precision 10⁻¹⁸. -/
theorem sharp_lower :
    (3439258728378 : ℝ) / 10 ^ 18 <
      (37266458018213287132414810713903145151123 /
        15750000000000000000000000000000000000000 : ℝ) -
      (6633776680679 / 10 ^ 12) * Real.log (500000 / 349999) := by
  linarith only [Article169.P05.log_cap]

/-- The signed coefficient lies strictly between the two stated decimal bounds. -/
theorem compare :
    (3439258 : ℝ) / 10 ^ 12 <
      (37266458018213287132414810713903145151123 /
        15750000000000000000000000000000000000000 : ℝ) -
      (6633776680679 / 10 ^ 12) * Real.log (500000 / 349999) ∧
    (37266458018213287132414810713903145151123 /
      15750000000000000000000000000000000000000 : ℝ) -
      (6633776680679 / 10 ^ 12) * Real.log (500000 / 349999) <
      (3439259 : ℝ) / 10 ^ 12 := by
  constructor
  · refine lt_trans ?_ sharp_lower
    norm_num
  · linarith only [Article169.P05.log_floor]

end Article169.P14
