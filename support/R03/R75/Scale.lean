import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option autoImplicit false
namespace R75
/-- The Euler derivative masses use dx/x on exactly [X,8X]. -/
theorem mass {Q a b c : ℝ} (hq : 1 ≤ Q) (ha : a ≤ 3) (hb : b ≤ 7 * Q)
    (hc : c ≤ 7 * Q + 63 * Q^2/2) : a + 2*b + c ≤ 56 * Q^2 := by
  nlinarith [sq_nonneg (Q-1)]

theorem scale {X Y t : ℝ} (hx : 0 < X) (hy : 0 < Y) (ht : 0 < t) :
    (28/Real.sqrt t) * (8/t^2) * (56 * (X/Y)^2) ≤
      13000 * (X/Y)^2 * (1/t^(5/2:ℝ) + X/t^3) := by
  have ee : t ^ (5/2:ℝ) = t^2 * Real.sqrt t := by
    rw [show (5/2:ℝ) = 2 + 1/2 by norm_num, Real.rpow_add ht, Real.rpow_two, Real.sqrt_eq_rpow]
  rw [ee]
  have hp : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  calc
    _ = 12544 * (X/Y)^2 * (1/(t^2 * Real.sqrt t)) := by field_simp; ring
    _ ≤ _ := by gcongr <;> norm_num; positivity
end R75
