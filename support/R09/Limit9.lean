import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
set_option autoImplicit false
noncomputable section
open Topology Filter Set
namespace GoldbachBelowTwo.Hydra051.Independent.R9

/-- The limit of the derivative, when it exists, must vanish at a finite horizontal asymptote. -/
theorem derivative_limit {f g : ℝ → ℂ} {u c : ℂ}
    (h : ∀ᶠ x in atTop, HasDerivAt f (g x) x)
    (hu : Tendsto f atTop (𝓝 u)) (hc : Tendsto g atTop (𝓝 c)) : c = 0 := by
  let F := fun x : ℝ => f x - (x:ℂ) * c
  have step : Tendsto (fun x => F (x+1) - F x) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨B,hB⟩ := eventually_atTop.1
      (h.and (Metric.tendsto_nhds.mp hc (ε/2) (by positivity)))
    filter_upwards [eventually_ge_atTop B] with x hx
    have ds (t : ℝ) (ht : t ∈ Ici B) : HasDerivWithinAt F (g t - c) (Ici B) t := by
      simpa only [F, Complex.ofReal_one, one_mul] using!
        ((hB t ht).1.sub ((hasDerivAt_id' t).ofReal_comp.mul_const c)).hasDerivWithinAt (s:=Ici B)
    have le := (convex_Ici B).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun t => g t - c) ds
      (fun t ht => (dist_eq_norm (g t) c ▸ (hB t ht).2.le : ‖g t - c‖ ≤ ε/2))
      (show x ∈ Ici B from hx) (show x+1 ∈ Ici B from hx.trans (le_add_of_nonneg_right one_pos.le))
    rw [dist_zero_right]
    simpa only [add_sub_cancel_left,norm_one,mul_one] using
      lt_of_le_of_lt le (by simp; linarith)
  have lim : Tendsto (fun x => F (x+1)-F x) atTop (𝓝 (-c)) := by
    have ht : Tendsto (fun x : ℝ => x + 1) atTop atTop := tendsto_atTop_mono
      (fun x => le_add_of_nonneg_right one_pos.le) tendsto_id
    have hv := ((hu.comp ht).sub hu).sub_const c
    rw [sub_self,zero_sub] at hv
    apply hv.congr
    intro x
    simp only [F, Function.comp_apply,Complex.ofReal_add,Complex.ofReal_one]
    ring
  exact neg_eq_zero.mp (tendsto_nhds_unique lim step)
#print axioms derivative_limit
end GoldbachBelowTwo.Hydra051.Independent.R9
