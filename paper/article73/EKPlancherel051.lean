import EKLimit051

/-! # Absolute Fubini for the square of the real-axis K kernel

Both copies use the defining half-line integral.  The dominating function on the two
remaining rays is `exp (-u/2) * exp (-v/2)`, independently of the real frequency.
No change of variables or evaluation of the resulting double integral is used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open MeasureTheory Set Filter GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.EKLimit

/-- The product before integration, in the order `x,(u,v)`. -/
def sqJoint (t : ℝ) (p : ℝ × ℝ × ℝ) : ℂ :=
  (Real.exp (-(Real.cosh p.2.1 + Real.cosh p.2.2) * p.1) : ℂ) *
    (Complex.cosh (2 * Complex.I * t * p.2.1) * Complex.cosh (2 * Complex.I * t * p.2.2))

/-- The remaining kernel with respect to `du dv`, with no external multiplier. -/
def sqKernel (t : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.cosh (2 * Complex.I * t * p.1) * Complex.cosh (2 * Complex.I * t * p.2) /
    ((Real.cosh p.1 + Real.cosh p.2 : ℝ) : ℂ)

private theorem sq_cosh_eq (t u : ℝ) :
    Complex.cosh (2 * Complex.I * t * u) = (Real.cos (2 * t * u) : ℂ) := by
  rw [show 2 * Complex.I * t * u = ((2 * t * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.cosh_mul_I, Complex.ofReal_cos]

private theorem sq_cosh_bound (t u : ℝ) : ‖Complex.cosh (2 * Complex.I * t * u)‖ ≤ 1 := by
  rw [sq_cosh_eq, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

/-- On the real spectral axis the defining integral is real, not necessarily positive. -/
theorem besselK_mul_self_eq_norm_sq (t x : ℝ) :
    besselK (2 * Complex.I * t) x * besselK (2 * Complex.I * t) x =
      ((‖besselK (2 * Complex.I * t) x‖ ^ 2 : ℝ) : ℂ) := by
  simp_rw [besselK, sq_cosh_eq, ← Complex.ofReal_mul, integral_complex_ofReal]
  rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]

/-- AM-GM applied to the two positive exponentials in the denominator. -/
private theorem sq_exp_bound (u v : ℝ) :
    (Real.cosh u + Real.cosh v)⁻¹ ≤
      Real.exp (-(1 / 2 : ℝ) * u) * Real.exp (-(1 / 2 : ℝ) * v) := by
  rw [← Real.exp_add, show -(1 / 2 : ℝ) * u + -(1 / 2 : ℝ) * v = -(u / 2 + v / 2) by ring,
    Real.exp_neg]
  refine (inv_le_inv₀ (add_pos (Real.cosh_pos u) (Real.cosh_pos v)) (Real.exp_pos _)).mpr ?_
  have he (x : ℝ) : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add, add_halves]
  have h := sq_nonneg (Real.exp (u / 2) - Real.exp (v / 2))
  rw [sub_sq, he, he] at h
  rw [Real.exp_add, Real.cosh_eq u, Real.cosh_eq v]
  linarith [Real.exp_pos (-u), Real.exp_pos (-v)]

/-- An integrable majorant for the integral of the norm, not the norm of the integral. -/
theorem sqJoint_norm_integral (t : ℝ) (p : ℝ × ℝ) :
    (∫ x in Ioi (0 : ℝ), ‖sqJoint t (x, p)‖) ≤
      Real.exp (-(1 / 2 : ℝ) * p.1) * Real.exp (-(1 / 2 : ℝ) * p.2) := by
  have hd := add_pos (Real.cosh_pos p.1) (Real.cosh_pos p.2)
  simp only [sqJoint, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos hd), mul_zero, Real.exp_zero,
    neg_div_neg_eq, one_div]
  refine le_trans (mul_le_of_le_one_right (inv_nonneg.mpr hd.le) ?_) (sq_exp_bound p.1 p.2)
  exact (mul_le_of_le_one_right (norm_nonneg _) (sq_cosh_bound t p.2)).trans (sq_cosh_bound t p.1)

/-- Absolute integrability on the three positive rays, including at frequency zero. -/
theorem sqJoint_integrable (t : ℝ) : Integrable (sqJoint t)
    ((volume.restrict (Ioi (0 : ℝ))).prod
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) := by
  have hm : Continuous (sqJoint t) := by unfold sqJoint; fun_prop
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · refine Eventually.of_forall fun p ↦ ?_
    have hd := add_pos (Real.cosh_pos p.1) (Real.cosh_pos p.2)
    exact (Integrable.ofReal (𝕜 := ℂ)
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0)).mul_const
        (Complex.cosh (2 * Complex.I * t * p.1) * Complex.cosh (2 * Complex.I * t * p.2))
  · have he : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u))
        (volume.restrict (Ioi 0)) := integrableOn_exp_mul_Ioi (by norm_num) 0
    refine Integrable.mono' (he.mul_prod he)
      hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    refine Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact sqJoint_norm_integral t p

/-- In the original order the product measure separates the two copies of K. -/
theorem sqJoint_integral_uv (t x : ℝ) :
    (∫ p, sqJoint t (x, p) ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi 0))) =
      besselK (2 * Complex.I * t) x * besselK (2 * Complex.I * t) x := by
  rw [besselK, ← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only [sqJoint]
  symm
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add,
    show -x * Real.cosh p.1 + -x * Real.cosh p.2 = -(Real.cosh p.1 + Real.cosh p.2) * x by ring]

/-- In the other order the Laplace integral contributes the reciprocal sum of coshes. -/
theorem sqJoint_integral_x (t : ℝ) (p : ℝ × ℝ) :
    (∫ x in Ioi (0 : ℝ), sqJoint t (x, p)) = sqKernel t p := by
  have hd := add_pos (Real.cosh_pos p.1) (Real.cosh_pos p.2)
  dsimp only [sqJoint, sqKernel]
  rw [integral_mul_const, integral_complex_ofReal, integral_exp_mul_Ioi (neg_neg_of_pos hd),
    mul_zero, Real.exp_zero, neg_div_neg_eq, one_div, Complex.ofReal_inv, div_eq_inv_mul]

/-- Integrability on the original ray, prior to any closed-form evaluation. -/
theorem besselK_mul_self_integrable (t : ℝ) :
    IntegrableOn (fun x ↦ besselK (2 * Complex.I * t) x * besselK (2 * Complex.I * t) x)
      (Ioi (0 : ℝ)) := by
  simpa only [IntegrableOn, sqJoint_integral_uv] using (sqJoint_integrable t).integral_prod_left

/-- Equivalently, square integrability of the norm against `dx`. -/
theorem besselK_norm_sq_integrable (t : ℝ) :
    IntegrableOn (fun x ↦ ‖besselK (2 * Complex.I * t) x‖ ^ 2) (Ioi (0 : ℝ)) := by
  simpa only [IntegrableOn, norm_mul, sq] using (besselK_mul_self_integrable t).norm

/-- Absolute integrability on the two remaining rays, in product-measure form. -/
theorem sqKernel_integrable (t : ℝ) : Integrable (sqKernel t)
    ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  simpa only [sqJoint_integral_x] using (sqJoint_integrable t).integral_prod_right

/-- The same assertion on the positive quadrant with the ambient product measure. -/
theorem sqKernel_integrableOn (t : ℝ) :
    IntegrableOn (sqKernel t) (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) := by
  rw [IntegrableOn, ← Measure.prod_restrict]
  exact sqKernel_integrable t

/-- Fubini reduction to the double half-line integral for any real spectral parameter. -/
theorem integral_besselK_mul_self (t : ℝ) :
    (∫ x in Ioi (0 : ℝ), besselK (2 * Complex.I * t) x * besselK (2 * Complex.I * t) x) =
      ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
        Complex.cosh (2 * Complex.I * t * u) * Complex.cosh (2 * Complex.I * t * v) /
          ((Real.cosh u + Real.cosh v : ℝ) : ℂ) := by
  have hi := sqJoint_integrable t
  calc
    _ = ∫ p, sqJoint t p ∂(volume.restrict (Ioi (0 : ℝ))).prod
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [integral_prod _ hi]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ (sqJoint_integral_uv t x).symm)
    _ = ∫ p, sqKernel t p ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi 0)) := by
      rw [integral_prod_symm _ hi]
      exact integral_congr_ae (Eventually.of_forall fun p ↦ sqJoint_integral_x t p)
    _ = _ := integral_prod _ (sqKernel_integrable t)

/-- The same reduction for the real squared norm, embedded into the complex numbers. -/
theorem integral_besselK_norm_sq (t : ℝ) :
    ((∫ x in Ioi (0 : ℝ), ‖besselK (2 * Complex.I * t) x‖ ^ 2 : ℝ) : ℂ) =
      ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), sqKernel t (u, v) := by
  rw [← integral_complex_ofReal]
  refine Eq.trans ?_ (integral_besselK_mul_self t)
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (besselK_mul_self_eq_norm_sq t x).symm)

end GoldbachBelowTwo.Hydra051.EKLimit
