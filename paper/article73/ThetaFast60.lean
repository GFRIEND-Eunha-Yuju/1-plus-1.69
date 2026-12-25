import ThetaBase60

/-! Uniform rapid decay after subtracting the residue theta's constant term. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped Classical UpperHalfPlane
open Filter Asymptotics
namespace GoldbachBelowTwo.Hydra051.ThetaBase60
open SeedMeasure60 PairGcd60
variable {q : ℕ}

/-- The same constant and threshold work for the full parameter family. -/
theorem rapid (r : Res q) {X : Type} (z : X → ℍ) (μ : Rows r → ℝ)
    (hμ : ∀ v, 0 < μ v) (hs : Summable (fun v ↦ (μ v)⁻¹ ^ 2))
    (hle : ∀ x v, μ v ≤ lam r (z x) v) :
    JointHeat60.UniformRapid (fun x t ↦ (theta r (z x) t : ℂ) - (const0 r : ℂ)) := by
  intro a
  obtain ⟨C, hC, h⟩ := ThetaLarge60.theta_rpow_family
    (L := fun x ↦ lam r (z x)) hμ hs hle a
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with t ht x
  rw [theta, Complex.ofReal_add, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
  exact ht x

/-- Evaluation at any parameter gives the ordinary real-power Big-O estimate. -/
theorem rapid_point {X : Type} {f : X → ℝ → ℂ} (h : JointHeat60.UniformRapid f)
    (x : X) (a : ℝ) : f x =O[atTop] (fun t : ℝ ↦ t ^ a) := by
  obtain ⟨C, _, hb⟩ := h a
  apply IsBigO.of_bound C
  filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with t ht ht0
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 a)]
  exact ht x

#print axioms rapid
#print axioms rapid_point
end GoldbachBelowTwo.Hydra051.ThetaBase60
