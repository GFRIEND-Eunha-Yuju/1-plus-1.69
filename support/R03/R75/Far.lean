import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option autoImplicit false
open MeasureTheory Set
namespace R75
theorem far_integral {R B : ℝ} {F : ℝ → ℝ} (hr : 1 ≤ R) (hb : 0 ≤ B)
    (hf : ContinuousOn F (Icc 1 R)) (h : ∀ w ∈ Icc 1 R, F w ≤ B / w ^ 2) :
    (∫ w in (1:ℝ)..R, F w) ≤ B := by
  have hn : ∀ w ∈ Icc 1 R, w ≠ 0 := fun w hw => (zero_lt_one.trans_le hw.1).ne'
  have hc : ContinuousOn (fun w : ℝ => B / w ^ 2) (Icc 1 R) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun w hw => pow_ne_zero 2 (hn w hw))
  have hi : IntervalIntegrable (fun w : ℝ => B / w ^ 2) volume 1 R :=
    ContinuousOn.intervalIntegrable_of_Icc hr hc
  refine (intervalIntegral.integral_mono_on hr
    (ContinuousOn.intervalIntegrable_of_Icc hr hf) hi h).trans ?_
  have hd : ∀ w ∈ uIcc 1 R, HasDerivAt (fun x : ℝ => -B / x) (B / w ^ 2) w := by
    rw [uIcc_of_le hr]
    intro w hw
    have d := (hasDerivAt_const w (-B)).div (hasDerivAt_id' w) (hn w hw)
    simp only [zero_mul, mul_one, zero_sub, neg_neg] at d
    exact d
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, div_one]
  linarith [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (zero_le_one.trans hr)]
end R75
