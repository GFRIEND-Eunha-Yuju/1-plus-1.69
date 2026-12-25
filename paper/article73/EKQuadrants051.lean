import EKLimit051

/-! # Folding the two real axes of the exponential kernel -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open MeasureTheory Set Filter
namespace GoldbachBelowTwo.Hydra051.EKLimit

/-- Fold the outer variable first. The two inner slices need only be integrable
almost everywhere, since reflection preserves Lebesgue measure. -/
private theorem fold_quadrants {F : ℝ × ℝ → ℂ} (hf : Integrable F) :
    (∫ p, F p) = ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
      (F (u, v) + F (-u, v)) + (F (u, -v) + F (-u, -v)) := by
  have hi : Integrable F ((volume : Measure ℝ).prod (volume : Measure ℝ)) := hf
  refine (integral_prod _ hi).trans ((FoldPairs.foldOne hi.integral_prod_left).trans ?_)
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  have hr := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [hi.prod_right_ae, hr.ae hi.prod_right_ae] with u hu hnu
  exact (integral_add hu hnu).symm.trans (FoldPairs.foldOne (hu.add hnu))

/-- The sum over the four sign choices factors into two hyperbolic cosines.
The denominator is even in each coordinate; neither individual phase is even. -/
theorem integral_exp_quadrants (t : ℝ)
    (hf : Integrable (fun p : ℝ × ℝ ↦ Complex.exp (2 * Complex.I * t * (p.1 + p.2)) /
      ((Real.cosh p.1 + Real.cosh p.2 : ℝ) : ℂ))) :
    (∫ p : ℝ × ℝ, Complex.exp (2 * Complex.I * t * (p.1 + p.2)) /
      ((Real.cosh p.1 + Real.cosh p.2 : ℝ) : ℂ)) =
      (4 : ℂ) * ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
        Complex.cosh (2 * Complex.I * t * u) * Complex.cosh (2 * Complex.I * t * v) /
          ((Real.cosh u + Real.cosh v : ℝ) : ℂ) := by
  rw [fold_quadrants hf, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  simp only [Real.cosh_neg, Complex.ofReal_add, Complex.ofReal_neg, mul_add, mul_neg,
    Complex.exp_add, Complex.cosh]
  ring

#print axioms integral_exp_quadrants

end GoldbachBelowTwo.Hydra051.EKLimit
