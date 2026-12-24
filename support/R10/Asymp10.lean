import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics
namespace GoldbachBelowTwo.Hydra051.Independent.R10
theorem asymptotic {c : ℝ} {N : ℝ → ℝ} (hc : 0 < c)
    (h : N ~[atTop] (fun x => c*x)) :
    Tendsto (fun x => N x / x) atTop (𝓝 c) := by
  have nz : ∀ᶠ x : ℝ in atTop, c*x ≠ 0 :=
    (eventually_gt_atTop 0).mono fun _ hx => mul_ne_zero hc.ne' hx.ne'
  have h1 := (isEquivalent_iff_tendsto_one nz).mp h
  have h2 := h1.mul_const c
  rw [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change N x / (c*x) * c = N x / x
  field_simp
#print axioms asymptotic
end GoldbachBelowTwo.Hydra051.Independent.R10
