import JournalK207
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Uniform lower bounds for the actual V7 K and its logarithmic average

The order is real and nonnegative, with no upper bound. We keep the signed real part
and identify the complex integral itself, not just an integral of absolute values.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open MeasureTheory Set GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal (ker ker_pos norm_K)
namespace GoldbachBelowTwo.Hydra051.KLower57

variable {θ X v y t : ℝ}

/-- Extend `Journal.ker_integrable` beyond order one by completing the square. -/
theorem ker_integrable_all (hθ : 0 ≤ θ) (hy : 0 < y) :
    IntegrableOn (ker θ y) (Ioi (0 : ℝ)) := by
  have hc : Continuous (ker θ y) := by unfold ker; fun_prop
  refine ((integrableOn_exp_neg_Ioi 0).integrable.const_mul
    (Real.exp (2 * (θ + 1) ^ 2 / y))).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  have hquad : t ^ 2 / 8 ≤ Real.cosh t := by
    have hl : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
    have h2 := pow_le_pow_left₀ (by positivity) hl 2
    rw [sq (Real.exp _), ← Real.exp_add, add_halves] at h2
    rw [Real.cosh_eq]
    linarith only [h2, Real.exp_pos (-t)]
  have hup : Real.cosh (θ * t) ≤ Real.exp (θ * t) := by
    rw [Real.cosh_eq]
    have h := Real.exp_le_exp.mpr (neg_le_self (mul_nonneg hθ ht0))
    linarith only [h]
  rw [Real.norm_of_nonneg (ker_pos _ _ _).le, ker]
  refine (mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hsq : (θ + 1) * t - y * (t ^ 2 / 8) ≤ 2 * (θ + 1) ^ 2 / y := by
    rw [le_div_iff₀ hy]
    nlinarith only [sq_nonneg (y * t - 4 * (θ + 1))]
  linarith only [hsq, mul_le_mul_of_nonneg_left hquad hy.le]

/-- The V7 complex K equals its nonnegative real norm for real order. -/
theorem K_eq_norm (θ y : ℝ) : besselK θ y = (‖besselK θ y‖ : ℂ) := by
  rw [norm_K, ← integral_complex_ofReal]
  simp only [besselK, ker, Complex.ofReal_mul, Complex.ofReal_cosh]

theorem K_re_eq_norm (θ y : ℝ) : (besselK θ y).re = ‖besselK θ y‖ := by
  exact congrArg Complex.re (K_eq_norm θ y)

/-- On the moving log strip the two factors have independent lower bounds. -/
private theorem strip_lower (hX : 1 ≤ X) (hθ : 0 ≤ θ) (hv2 : v ≤ 2)
    (ht : t ∈ Icc (Real.log X) (Real.log (2 * X))) :
    Real.exp (-5 / 2) * (X ^ θ / 2) ≤ ker θ (v / X) t := by
  have hp := zero_lt_one.trans_le hX
  have ht0 := (Real.log_nonneg hX).trans ht.1
  have hc : Real.cosh t ≤ 5 * X / 4 := by
    refine (Real.cosh_strictMonoOn.monotoneOn (mem_Ici.mpr ht0)
      (mem_Ici.mpr (ht0.trans ht.2)) ht.2).trans ?_
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by positivity : 0 < 2 * X)]
    have hi : (2 * X)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le two_pos (by linarith only [hX])
    linarith only [hi, hX]
  have hexp : Real.exp (-5 / 2) ≤ Real.exp (-(v / X) * Real.cosh t) := by
    rw [Real.exp_le_exp, neg_div, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hp]
    linarith only [hc, mul_le_mul_of_nonneg_right hv2 (Real.cosh_pos t).le]
  have hpow : X ^ θ / 2 ≤ Real.cosh (θ * t) := by
    rw [Real.cosh_eq, Real.rpow_def_of_pos hp, mul_comm (Real.log X) θ]
    linarith only [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1 hθ),
      Real.exp_pos (-(θ * t))]
  exact mul_le_mul hexp hpow (by positivity) (Real.exp_pos _).le

/-- Pointwise estimate for the actual integral on `(0,∞)`, including `X = 1` and `θ = 0`. -/
theorem K_norm_lower (hX : 1 ≤ X) (hθ : 0 ≤ θ) (hv1 : 1 ≤ v) (hv2 : v ≤ 2) :
    Real.log 2 * Real.exp (-5 / 2) * X ^ θ / 2 ≤ ‖besselK θ (v / X)‖ := by
  have hp := zero_lt_one.trans_le hX
  have hy := div_pos (zero_lt_one.trans_le hv1) hp
  have hlog : Real.log X ≤ Real.log (2 * X) :=
    Real.log_le_log hp (by linarith only [hp])
  have hsub : Ioc (Real.log X) (Real.log (2 * X)) ⊆ Ioi (0 : ℝ) :=
    fun _ ht ↦ (Real.log_nonneg hX).trans_lt ht.1
  have hc : Continuous (ker θ (v / X)) := by unfold ker; fun_prop
  rw [norm_K]
  calc
    _ = ∫ _ in Real.log X..Real.log (2 * X), Real.exp (-5 / 2) * (X ^ θ / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, Real.log_mul two_ne_zero hp.ne']
      ring
    _ ≤ ∫ t in Real.log X..Real.log (2 * X), ker θ (v / X) t :=
      intervalIntegral.integral_mono_on hlog intervalIntegrable_const
        (hc.intervalIntegrable _ _) fun _ ht ↦ strip_lower hX hθ hv2 ht
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hlog]
      exact setIntegral_mono_set (ker_integrable_all hθ hy)
        (Filter.Eventually.of_forall fun t ↦ (ker_pos θ (v / X) t).le) hsub.eventuallySubset

/-- Signed version: no absolute value or phase assumption on the conclusion. -/
theorem K_lower (hX : 1 ≤ X) (hθ : 0 ≤ θ) (hv1 : 1 ≤ v) (hv2 : v ≤ 2) :
    Real.log 2 * Real.exp (-5 / 2) * X ^ θ / 2 ≤ (besselK θ (v / X)).re := by
  rw [K_re_eq_norm]
  exact K_norm_lower hX hθ hv1 hv2

private theorem K_anti (hθ : 0 ≤ θ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖besselK θ b‖ ≤ ‖besselK θ a‖ := by
  rw [norm_K, norm_K]
  apply setIntegral_mono_on (ker_integrable_all hθ (ha.trans_le hab))
    (ker_integrable_all hθ ha) measurableSet_Ioi
  intro t _
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hab) (Real.cosh_pos t).le)) (Real.cosh_pos _).le

/-- No extra continuity or integrability hypothesis on the logarithmic average. -/
theorem H_integrable (hX : 1 ≤ X) (hθ : 0 ≤ θ) :
    IntervalIntegrable (fun v : ℝ ↦ (besselK θ (v / X)).re / v) volume 1 2 := by
  have hp := zero_lt_one.trans_le hX
  simp_rw [K_re_eq_norm]
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le one_le_two]
  intro a ha b _ hab
  have ha0 := zero_lt_one.trans_le ha.1
  exact div_le_div₀ (norm_nonneg _)
    (K_anti hθ (div_pos ha0 hp) (div_le_div_of_nonneg_right hab hp.le)) ha0 hab

/-- The R57 radial factor, with the second `log 2` coming from `dv/v`. -/
theorem H_lower (hX : 1 ≤ X) (hθ : 0 ≤ θ) :
    Real.log 2 ^ 2 * Real.exp (-5 / 2) * X ^ θ / 2 ≤
      ∫ v in (1 : ℝ)..2, (besselK θ (v / X)).re / v := by
  let c := Real.log 2 * Real.exp (-5 / 2) * X ^ θ / 2
  have hc : ContinuousOn (fun v : ℝ ↦ c / v) (uIcc 1 2) := by
    rw [uIcc_of_le one_le_two]
    exact continuousOn_const.div continuousOn_id fun v hv ↦ (zero_lt_one.trans_le hv.1).ne'
  calc
    _ = ∫ v in (1 : ℝ)..2, c / v := by
      simp only [div_eq_mul_inv c, intervalIntegral.integral_const_mul,
        integral_inv_of_pos zero_lt_one two_pos, div_one]
      unfold c
      ring
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on one_le_two hc.intervalIntegrable
        (H_integrable hX hθ) ?_
      intro v hv
      exact div_le_div_of_nonneg_right (K_lower hX hθ hv.1 hv.2) (zero_le_one.trans hv.1)

private theorem complex_integrand (θ X : ℝ) :
    (fun v : ℝ ↦ besselK θ (v / X) / (v : ℂ)) =
      fun v : ℝ ↦ (((besselK θ (v / X)).re / v : ℝ) : ℂ) := by
  funext v
  rw [Complex.ofReal_div, K_re_eq_norm, ← K_eq_norm]

theorem H_complex_integrable (hX : 1 ≤ X) (hθ : 0 ≤ θ) :
    IntervalIntegrable (fun v : ℝ ↦ besselK θ (v / X) / (v : ℂ)) volume 1 2 := by
  rw [complex_integrand]
  have h := H_integrable hX hθ
  exact ⟨h.1.ofReal, h.2.ofReal⟩

/-- Equality of complex scalars, so the common radial factor can leave a complex sum. -/
theorem H_complex_eq (θ X : ℝ) :
    (∫ v in (1 : ℝ)..2, besselK θ (v / X) / (v : ℂ)) =
      ((∫ v in (1 : ℝ)..2, (besselK θ (v / X)).re / v : ℝ) : ℂ) := by
  rw [complex_integrand, intervalIntegral.integral_ofReal]

theorem H_complex_lower (hX : 1 ≤ X) (hθ : 0 ≤ θ) :
    Real.log 2 ^ 2 * Real.exp (-5 / 2) * X ^ θ / 2 ≤
      (∫ v in (1 : ℝ)..2, besselK θ (v / X) / (v : ℂ)).re := by
  rw [H_complex_eq, Complex.ofReal_re]
  exact H_lower hX hθ

#print axioms K_norm_lower
#print axioms K_lower
#print axioms H_integrable
#print axioms H_lower
#print axioms H_complex_integrable
#print axioms H_complex_eq
#print axioms H_complex_lower
end GoldbachBelowTwo.Hydra051.KLower57
