import EKLimit051
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The beta factor of the uncut opposite-sign transform

The change of variables is separate.  Reflection applies on the full open strip away
from zero; the central uncut integral is already evaluated by `EKLimit.raw_zero`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachBelowTwo.Hydra051.EKLimit

/-- The two beta arguments have positive real parts and sum to two. -/
theorem beta_strip (z : ℂ) (hz : |z.re| < 1) (hne : z ≠ 0) :
    2 * Complex.betaIntegral (1 + z) (1 - z) =
      2 * (Real.pi : ℂ) * z / Complex.sin (Real.pi * z) := by
  have hp : 0 < (1 + z).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith [(abs_lt.mp hz).1]
  have hm : 0 < (1 - z).re := by
    rw [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr (abs_lt.mp hz).2
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hp hm,
    show 1 + z + (1 - z) = (1 : ℂ) + 1 by ring,
    Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, one_mul, div_one,
    add_comm 1 z, Complex.Gamma_add_one z hne, mul_assoc z, Complex.Gamma_mul_Gamma_one_sub]
  ring

/-- Substitute `z = 2it`. Only the nonzero factor `I` is cancelled in the quotient. -/
theorem beta_two_I_mul {t : ℂ} (ht : 2 * |t.im| < 1) (ht0 : t ≠ 0) :
    2 * Complex.betaIntegral (1 + 2 * Complex.I * t) (1 - 2 * Complex.I * t) =
      4 * (Real.pi : ℂ) * t / Complex.sinh (2 * (Real.pi : ℂ) * t) := by
  have hz : |(2 * Complex.I * t).re| < 1 := by
    rw [show 2 * Complex.I * t = (t + t) * Complex.I by ring,
      Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, abs_neg,
      Complex.add_im, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ht
  have hne : 2 * Complex.I * t ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ht0
  rw [beta_strip _ hz hne,
    show (Real.pi : ℂ) * (2 * Complex.I * t) = (2 * (Real.pi : ℂ) * t) * Complex.I by ring,
    Complex.sin_mul_I,
    show 2 * (Real.pi : ℂ) * (2 * Complex.I * t) = 4 * (Real.pi : ℂ) * t * Complex.I by ring,
    mul_div_mul_right _ _ Complex.I_ne_zero]

/-- Remove the two factors of two without assuming that `sinh (2πt)` is nonzero. -/
theorem rawValue_of_product {b : ℝ} {t r : ℂ} (hb : 0 < b) (ht0 : t ≠ 0)
    (h : (2 * (Real.sinh b : ℂ)) * (2 * r) =
      (2 * Complex.sin (2 * t * b) / (2 * t)) *
        (4 * (Real.pi : ℂ) * t / Complex.sinh (2 * (Real.pi : ℂ) * t))) :
    r = rawValue b t := by
  have hs := Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hb).ne'
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hs) two_ne_zero)
  rw [mul_assoc _ 2 r, h, rawValue, ite_eq_right ht0, ← mul_assoc (2 : ℂ) (Real.pi : ℂ) t]
  by_cases hd : Complex.sinh (2 * (Real.pi : ℂ) * t) = 0
  · simp [hd]
  field_simp
  ring

/-- Direct handoff from the product with the unevaluated beta integral. -/
theorem rawValue_of_beta {b : ℝ} {t r : ℂ} (hb : 0 < b) (ht : 2 * |t.im| < 1) (ht0 : t ≠ 0)
    (h : (2 * (Real.sinh b : ℂ)) * (2 * r) =
      (2 * Complex.sin (2 * t * b) / (2 * t)) *
        (2 * Complex.betaIntegral (1 + 2 * Complex.I * t) (1 - 2 * Complex.I * t))) :
    r = rawValue b t := by
  rw [beta_two_I_mul ht ht0] at h
  exact rawValue_of_product hb ht0 h

end GoldbachBelowTwo.Hydra051.EKLimit
