import R61.Base61

/-! The Q20 half-level obstruction, exposed as an R61 theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
open scoped Classical

namespace Article169.BQ02

/-- A rank-four cover forces at least half a unit of weight on every
point in the lower quarter of the admissible interval. -/
theorem half_level_obstruction {r : ℝ} {w C : ℝ → ℝ}
    (h : BQ20.Cover r w C) {z : ℝ}
    (hz : 0.105 ≤ z) (ht : z ≤ 0.25) :
    (1 : ℝ) / 2 ≤ w z := by
  have htest := h.test z (1 - r - 2 * z) hz
    (by linarith only [h.hi, ht]) (by ring)
  rw [h.cutoff (1 - r - 2 * z) (by linarith only [ht])] at htest
  linarith only [htest]

end Article169.BQ02