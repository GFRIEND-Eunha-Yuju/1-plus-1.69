import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Filter Topology Set
namespace GoldbachBelowTwo.Hydra051.Independent
namespace R14
namespace K07

/-- Uniform decay on the strip makes the difference of the two vertical integrals vanish. -/
theorem tendsto_wall_of_cosh_bound (F : ℂ → ℂ) (hF : Continuous F)
    {a B : ℝ} (ha : 0 ≤ a) (hB : 0 < B)
    (bd : ∀ R y : ℝ, y ∈ Icc 0 a →
      ‖F ((R : ℂ) + y * Complex.I)‖ ≤ Real.exp (-B * Real.cosh R)) :
    Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..a,
      (F ((R : ℂ) + y * Complex.I) - F ((-R : ℂ) + y * Complex.I))) atTop (𝓝 0) := by
  have hc : Tendsto Real.cosh atTop atTop := by
    refine tendsto_atTop_mono ?_
      (Real.tendsto_exp_atTop.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
    intro R
    rw [Real.cosh_eq]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) (by norm_num)
  have he : Tendsto (fun R : ℝ ↦ Real.exp (-B * Real.cosh R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hc.const_mul_atTop_of_neg (neg_lt_zero.mpr hB))
  have hlim : Tendsto (fun R : ℝ ↦ a * (2 * Real.exp (-B * Real.cosh R))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (he.const_mul 2).const_mul a
  refine squeeze_zero_norm ?_ hlim
  intro R
  let g : ℝ → ℂ := fun y ↦ F ((R : ℂ) + y * Complex.I) - F ((-R : ℂ) + y * Complex.I)
  have hg : Continuous g := by
    unfold g
    fun_prop
  calc
    ‖∫ y in (0 : ℝ)..a, g y‖ ≤ ∫ y in (0 : ℝ)..a, ‖g y‖ :=
      intervalIntegral.norm_integral_le_integral_norm ha
    _ ≤ ∫ _ in (0 : ℝ)..a, 2 * Real.exp (-B * Real.cosh R) := by
      refine intervalIntegral.integral_mono_on ha (hg.norm.intervalIntegrable _ _)
        intervalIntegrable_const ?_
      intro y hy
      have hneg : ‖F ((-R : ℂ) + y * Complex.I)‖ ≤ Real.exp (-B * Real.cosh R) := by
        simpa only [Complex.ofReal_neg, Real.cosh_neg] using bd (-R) y hy
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (bd R y hy) hneg)
    _ = a * (2 * Real.exp (-B * Real.cosh R)) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

#print axioms tendsto_wall_of_cosh_bound

end K07
end R14
end GoldbachBelowTwo.Hydra051.Independent
