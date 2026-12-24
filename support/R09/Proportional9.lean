import F10
import F19
import Limit9
import Finish8
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Radial
variable {v w p : ℝ → ℂ}

theorem coeff_zero (hv : ODE p v) (hw : ODE p w)
    (hv0 : ∃ M : ℝ, ∀ y : ℝ, 0 < y → ‖v y‖ ≤ M)
    {C : ℝ} (hp : ∀ y : ℝ, 1 ≤ y → ‖p y‖ ≤ C)
    (hw0 : Tendsto w atTop (𝓝 0)) {W : ℂ}
    (e : ∀ y : ℝ, 0 < y → v y * deriv w y - deriv v y * w y = W) :
    W = 0 := by
  obtain ⟨K,hK⟩ := F19.bounded_deriv hp hv hv0
  obtain ⟨M,hM⟩ := hv0
  have small {f : ℝ → ℂ} {B : ℝ} (h : ∀ y : ℝ, 1 ≤ y → ‖f y‖ ≤ B) :
      Tendsto (fun y => f y * w y) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have a : Tendsto (fun y => B * ‖w y‖) atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using hw0.norm.const_mul B
    refine squeeze_zero' (.of_forall fun y => norm_nonneg _) ?_ a
    filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h y hy) (norm_nonneg _)
  have top : Tendsto (fun y => W + 2 * (deriv v y * w y)) atTop (𝓝 W) := by
    simpa using ((small hK).const_mul (2:ℂ)).const_add W
  apply derivative_limit (f:=fun y => v y * w y) _
    (small (fun y h => hM y (one_pos.trans_le h))) top
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  rw [← e y hy]
  convert (hv y hy).1.mul (hw y hy).1 using 1
  ring

theorem proportional (hp : ContinuousOn p (Ioi 0))
    (hv : ODE p v) (hw : ODE p w)
    (h : ∀ y : ℝ, 0 < y → v y * deriv w y - deriv v y * w y = 0)
    (nz : ∃ y : ℝ, 0 < y ∧ w y ≠ 0) :
    ∃ c : ℂ, ∀ y : ℝ, 0 < y → v y = c * w y := by
  obtain ⟨y,hy,hn⟩ := nz
  let c := v y / w y
  let f := fun x => c * w x
  have dx (x : ℝ) (hx : 0 < x) : deriv f x = c * deriv w x :=
    ((hw x hx).1.const_mul c).deriv
  have hf : ODE p f := by
    intro x hx
    rw [dx x hx]
    refine ⟨(hw x hx).1.const_mul c,?_⟩
    have e : p x * f x = c * (p x * w x) := by unfold f;ring
    rw [e]
    refine ((hw x hx).2.const_mul c).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with r hr
    exact dx r hr
  have he : v y = f y := (div_mul_cancel₀ _ hn).symm
  have hd : deriv v y = deriv f y := by
    rw [dx y hy]
    unfold c
    field_simp
    linear_combination -(h y hy)
  exact ⟨c,fun _ hy' => F10.uniq hp hv hf hy he hd hy'⟩

theorem pot_cont (a : ℝ) (n : ℤ) : ContinuousOn (pot a n) (Ioi 0) := by
  unfold pot
  refine continuousOn_const.sub (continuousOn_const.div (Complex.continuous_ofReal.continuousOn.pow 2) ?_)
  exact fun x hx => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))

theorem pot_bound (a : ℝ) (n : ℤ) :
    ∀ y : ℝ, 1 ≤ y → ‖pot a n y‖ ≤ ‖(frequency n:ℂ)^2‖ + ‖(a:ℂ)‖ := by
  intro y hy
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_div,norm_pow,Complex.norm_real y,Real.norm_of_nonneg (by linarith : 0 ≤ y)]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ hy)

#print axioms coeff_zero
#print axioms proportional
end Radial

end R9
end GoldbachBelowTwo.Hydra051.Independent
