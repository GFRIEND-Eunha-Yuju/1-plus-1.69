import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option autoImplicit false
open MeasureTheory Set
namespace R75
theorem log_integral {a : ℝ} {F : ℝ → ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hf : ContinuousOn F (Icc a 1)) (h : ∀ w ∈ Icc a 1, F w ≤ 3 / w) :
    (∫ w in a..1, F w) ≤ 3 * |Real.log a| := by
  have hn : ∀ w ∈ Icc a 1, w ≠ 0 := fun w hw => (ha.trans_le hw.1).ne'
  have hc : ContinuousOn (fun w : ℝ => 3 / w) (Icc a 1) :=
    continuousOn_const.div continuousOn_id hn
  refine (intervalIntegral.integral_mono_on ha1
    (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ha1 hf)
    (ContinuousOn.intervalIntegrable_of_Icc ha1 hc) h).trans ?_
  have hn' : (0 : ℝ) ∉ uIcc a 1 := by
    rw [uIcc_of_le ha1]; exact fun hz => hn 0 hz rfl
  have e : (fun w : ℝ => 3 / w) = fun w => 3 * (1 / w) := by funext w; ring
  rw [e, intervalIntegral.integral_const_mul, integral_one_div hn', one_div, Real.log_inv,
    abs_of_nonpos (Real.log_nonpos ha.le ha1)]
end R75
