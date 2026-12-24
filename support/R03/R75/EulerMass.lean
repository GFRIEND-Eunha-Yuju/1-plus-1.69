import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace R75

theorem log_eight : Real.log 8 ≤ 9/4 := by
  rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
  norm_num
  linarith [Real.log_two_lt_d9]

def major (Y x : ℝ) := 1 / x + 3 / Y + x * (1/Y^2)

theorem major_integrable {X Y : ℝ} (hx : 0 < X) :
    IntervalIntegrable (major Y) volume X (8*X) := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by linarith)
  have d : ContinuousOn (fun x : ℝ => 1/x) (Icc X (8*X)) :=
    continuousOn_const.div continuousOn_id (fun _ h => (hx.trans_le h.1).ne')
  exact (d.add
    continuousOn_const).add (continuousOn_id.mul continuousOn_const)

/-- Integrate the majorant of |D²g| + 2|Dg| + |g| in dx/x, not dx. -/
theorem major_mass {X Y : ℝ} (hx : 0 < X) (hy : 0 < Y) :
    (∫ x in X..8*X, major Y x) ≤ 3 + 2*(7*(X/Y)) + (7*(X/Y) + 63*(X/Y)^2/2) := by
  have hab : X ≤ 8*X := by linarith
  have hn : 0 ∉ uIcc X (8*X) := by rw [uIcc_of_le hab]; exact fun h => hx.not_ge h.1
  have a : IntervalIntegrable (fun x : ℝ => 1/x) volume X (8*X) :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (continuousOn_const.div continuousOn_id (fun _ h => (hx.trans_le h.1).ne'))
  have b : IntervalIntegrable (fun _ : ℝ => 3/Y) volume X (8*X) := intervalIntegrable_const
  have c : IntervalIntegrable (fun x : ℝ => x*(1/Y^2)) volume X (8*X) :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  unfold major
  rw [intervalIntegral.integral_add (a.add b) c, intervalIntegral.integral_add a b,
      integral_one_div hn, mul_div_cancel_right₀ _ hx.ne', intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_mul_const, integral_id]
  calc
    _ ≤ 3 + (8*X-X)*(3/Y) + ((8*X)^2-X^2)/2 * (1/Y^2) := by linarith only [log_eight]
    _ = _ := by field_simp; ring

theorem major_norm {X Y B : ℝ} {f : ℝ → ℂ} (hx : 0 < X) (hy : 0 < Y) (hb : 0 ≤ B)
    (hf : ∀ x ∈ Icc X (8*X), ‖f x‖ ≤ B * major Y x) :
    ‖∫ x in X..8*X, f x‖ ≤ B * (3 + 2*(7*(X/Y)) + (7*(X/Y) + 63*(X/Y)^2/2)) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le (f := f) (g := fun x => B * major Y x)
    (show X ≤ 8*X by linarith) (Filter.Eventually.of_forall (fun x hh => hf x ⟨hh.1.le,hh.2⟩))
    ((major_integrable hx).const_mul B)
  rw [intervalIntegral.integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (major_mass hx hy) hb)
#print axioms major_norm
end R75
