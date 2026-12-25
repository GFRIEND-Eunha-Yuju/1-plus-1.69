import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
/-! A compact horizontal integral of a jointly continuous family that is entire
in the spectral parameter is entire. No bounds on derivatives are assumed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped Topology
open MeasureTheory Filter Metric
namespace GoldbachBelowTwo.Hydra051.Moments60

theorem integral_entire {F : ℝ → ℂ → ℂ} (hc : Continuous F.uncurry)
    (hd : ∀ x : ℝ, Differentiable ℂ (F x)) :
    Differentiable ℂ (fun s : ℂ => ∫ x in (0:ℝ)..1, F x s) := by
  simp_rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 from zero_le_one)]
  intro s
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have ct (z : ℂ) : Continuous (fun x : ℝ => F x z) :=
    hc.comp (Continuous.prodMk_left z)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1) |>.prod
    (isCompact_closedBall s 2)).exists_bound_of_continuousOn hc.continuousOn
  have hb : ∀ᵐ x : ℝ ∂μ, ∀ z ∈ ball s 1, ‖deriv (F x) z‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with x hx
    intro z hz
    have h : ∀ w ∈ sphere z 1, ‖F x w‖ ≤ C := by
      intro w hw
      refine hC (x,w) ⟨Set.Ioc_subset_Icc_self hx, ?_⟩
      change w ∈ closedBall s 2
      have ht := dist_triangle w z s
      rw [mem_ball] at hz
      rw [mem_sphere] at hw
      rw [mem_closedBall]; linarith
    simpa only [div_one] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (c:=z) one_pos (hd x).diffContOnCl h
  have hm : AEStronglyMeasurable (fun x : ℝ => deriv (F x) s) μ :=
    ((measurable_deriv_with_param hc).comp (Continuous.prodMk_left s).measurable).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun z x => F x z) (F':=fun z x => deriv (F x) z) (μ:=μ)
    (bound:=fun _ => C) (ball_mem_nhds s one_pos)
    (Eventually.of_forall fun z => (ct z).aestronglyMeasurable)
    (ct s).integrableOn_Ioc hm hb (continuous_const (y:=C)).integrableOn_Ioc
    (Eventually.of_forall fun x z _ => (hd x z).hasDerivAt)).2.differentiableAt

#print axioms integral_entire
end GoldbachBelowTwo.Hydra051.Moments60
