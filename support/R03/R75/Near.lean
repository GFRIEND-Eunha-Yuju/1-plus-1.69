import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option autoImplicit false
open MeasureTheory Set
namespace R75
/-- The near-origin interval is cut at Y or 1, never at zero in the logarithmic part. -/
theorem near_integral {a Y : ℝ} {F : ℝ → ℝ} (ha : 0 ≤ a)
    (hf : ContinuousOn F (Icc 0 a)) (h : ∀ w ∈ Icc 0 a, F w ≤ 3 / Y) :
    (∫ w in (0:ℝ)..a, F w) ≤ a * (3 / Y) := by
  have e := intervalIntegral.integral_mono_on ha
    (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ha hf)
    (intervalIntegrable_const (c := 3 / Y)) h
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using e
end R75
