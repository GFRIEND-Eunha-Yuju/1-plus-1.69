import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option autoImplicit false
namespace R75
/-- Curvature in the stationary strip. The square comparison covers both signs. -/
theorem curvature {t x v a : ℝ} (ht : 16 ≤ t) (hx : 0 ≤ x) (hx' : x ≤ t / 2)
    (ha : 0 ≤ a) (hs : |2*t - v| ≤ Real.sqrt t) (h : v^2 - x^2 ≤ a^2) : t ≤ a := by
  have hr : Real.sqrt t ≤ t/4 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  have hv : 7*t/4 ≤ v := by linarith [(abs_le.mp hs).2]
  have e : (7*t/4)^2 ≤ v^2 := by nlinarith
  have f : x^2 ≤ (t/2)^2 := by nlinarith
  nlinarith [sq_nonneg t]

theorem kernel_bound {t A : ℝ} (ht : 16 ≤ t)
    (h : A ≤ 4 * (1/t + 6/Real.sqrt t)) : A ≤ 28/Real.sqrt t := by
  have ht0 : 0 < t := by linarith
  have e : Real.sqrt t ≤ t := Real.sqrt_le_iff.mpr ⟨ht0.le, by nlinarith⟩
  have hi := one_div_le_one_div_of_le (Real.sqrt_pos.mpr ht0) e
  simp only [div_eq_mul_inv] at h hi ⊢
  linarith only [h,hi]
end R75
