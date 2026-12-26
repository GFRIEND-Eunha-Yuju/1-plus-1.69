import R61.Q01
import R61.Q02
import R61.Q04
import R61.Q05
import R61.Q08
import R61.Q13
import R61.Q16
import R61.Q20

/-! Candidate import closure for the completed R61 Q modules. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.Pool61

theorem q20_root_cap_available {r : ℝ} (ha : 100/1149 ≤ r) (hb : r ≤ 0.105) :
    q20Root r < rootUpper :=
  root_cap ha hb

end Article169.Pool61
