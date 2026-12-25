import EKConv051
import EKReflect051
import EKInterval051
import EKShift051
import EKBeta051
import EKLogistic051
/-! Absolute Fubini and real translations at complex frequency. No contour
shift, asymptotic or Bessel table is an assumption of `raw_eval`. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
noncomputable section
namespace GoldbachBelowTwo.Hydra051.EKLimit
open MeasureTheory Set Filter Topology EKUnique FoldPairs

private theorem translated_density {b : ℝ} (hb : 0 < b) (t : ℂ) (y : ℝ) :
    (∫ v in Ioc (-b) b, Complex.exp (-(2 * Complex.I * t) * v) *
      (Complex.exp (2 * Complex.I * t * ((y + v : ℝ) : ℂ)) /
        ((1 + Real.cosh (y + v) : ℝ) : ℂ))) =
    (2 * (Real.sinh b : ℂ)) * (Complex.exp (2 * Complex.I * t * y) /
      ((Real.cosh y + Real.cosh b : ℝ) : ℂ)) := by
  have e (v : ℝ) : -(2 * Complex.I * t) * v + 2 * Complex.I * t * ((y+v : ℝ) : ℂ) =
      2 * Complex.I * t * y := by rw [Complex.ofReal_add]; ring
  simp_rw [div_eq_mul_inv,← mul_assoc (Complex.exp _) (Complex.exp _),← Complex.exp_add,e]
  rw [integral_const_mul,integral_cosh_shift_complex hb]
  ring

/-- The frequency is allowed anywhere in the open strip, not just on the spectral cross. -/
theorem raw_eval_ne {b : ℝ} (hb : 0 < b) {t : ℂ} (ht : 2 * |t.im| < 1) (hne : t ≠ 0) :
    (∫ x in Ioi (0 : ℝ), raw b t x) = rawValue b t := by
  have hz : |(2 * Complex.I * t).re| < 1 := by
    rw [show 2 * Complex.I * t = (t + t) * Complex.I by ring,
      Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, abs_neg,
      Complex.add_im, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ht
  obtain ⟨hf,hval⟩ := integrable_integral_logistic hz
  obtain ⟨hconv,hint⟩ := conv_fubini hf (integrableOn_interval_exp b t)
  simp_rw [translated_density hb t] at hint hconv
  have hs : 2 * (Real.sinh b : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hb).ne')
  have hi : Integrable (fun y : ℝ => Complex.exp (2 * Complex.I * t * y) /
      ((Real.cosh y + Real.cosh b : ℝ) : ℂ)) := by
    simpa only [inv_mul_cancel_left₀ hs] using hint.const_mul (2 * (Real.sinh b : ℂ))⁻¹
  rw [integral_const_mul,integral_exp_eq_two_mul_cosh b t hi,← raw_integral_eq b ht,
    integral_interval_exp hb hne,hval] at hconv
  exact rawValue_of_beta hb ht hne hconv

theorem raw_eval {b : ℝ} (hb : 0 < b) {t : ℂ} (ht : 2 * |t.im| < 1) :
    (∫ x in Ioi (0 : ℝ), raw b t x) = rawValue b t := by
  by_cases h : t = 0
  · subst t; exact raw_zero hb
  exact raw_eval_ne hb ht h

theorem limit_u {b : ℝ} (hb : 0 < b) {t : ℂ} (ht : strip t) :
    Tendsto (fun k => negK (EKTest.u b k) t) atTop (𝓝 (EKLaplace.S t b * wt t)) :=
  tendsto_negK_u hb ht (raw_eval hb ht.1)

theorem approx_of_tail
    (htail : ∀ b : ℝ, 0 < b → ∃ C : ℝ, ∀ k : ℕ, ∀ u : ℝ, 1 < |u| →
      ‖negK (EKTest.u b k) u‖ ≤ C * ((1 + |u|) ^ 3)⁻¹) : approx test negK :=
  approx_of_raw_and_tail (fun _ hb _ ht _ => raw_eval hb ht.1) htail
end GoldbachBelowTwo.Hydra051.EKLimit
