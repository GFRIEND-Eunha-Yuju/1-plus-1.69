import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Absolute convergence on the full signed lattice. Unlike the primitive sum in
`Review208.lattice_summable`, the origin is present, with total division and cpow. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane
namespace GoldbachBelowTwo.Hydra051.NormSum60

variable (z : ℍ) {s : ℂ}

/-- Exact norm, including a vanishing denominator. -/
theorem norm_term (hs : s.re ≠ 0) (v : ℤ × ℤ) :
    ‖((z.im : ℂ) / (‖(v.1 : ℂ) * (z : ℂ) + v.2‖ : ℂ) ^ 2) ^ s‖ =
      z.im ^ s.re * ‖(v.1 : ℂ) * (z : ℂ) + v.2‖ ^ (-(2 * s.re)) := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_div,
    Complex.norm_cpow_eq_rpow_re_of_nonneg (div_nonneg z.im_pos.le (sq_nonneg _)) hs,
    Real.div_rpow z.im_pos.le (sq_nonneg _), Real.rpow_neg (norm_nonneg _),
    Real.rpow_mul (norm_nonneg _), Real.rpow_two, div_eq_mul_inv]

/-- All integer pairs, with no primitivity, sign or nonvanishing restriction. -/
theorem summable_norm_cpow (hs : 1 < s.re) :
    Summable (fun v : ℤ × ℤ ↦
      ((z.im : ℂ) / (‖(v.1 : ℂ) * (z : ℂ) + v.2‖ : ℂ) ^ 2) ^ s) := by
  have hk : 2 < 2 * s.re := by linarith
  have hsum := ((EisensteinSeries.summable_one_div_norm_rpow hk).mul_left
    (EisensteinSeries.r z ^ (-(2 * s.re)))).mul_left (z.im ^ s.re)
  apply (finTwoArrowEquiv ℤ).summable_iff.mp
  refine hsum.of_norm_bounded fun v ↦ ?_
  exact (norm_term z (show s.re ≠ 0 by linarith) (v 0, v 1)).le.trans
    (mul_le_mul_of_nonneg_left (EisensteinSeries.summand_bound z
      (by linarith : 0 ≤ 2 * s.re) v) (Real.rpow_nonneg z.im_pos.le _))

/-- Compatibility with the real height convention used for orbit sums. -/
theorem summable_normSq (hs : 1 < s.re) :
    Summable (fun v : ℤ × ℤ ↦
      ((z.im / Complex.normSq ((v.1 : ℂ) * (z : ℂ) + v.2) : ℝ) : ℂ) ^ s) := by
  simpa only [Complex.normSq_eq_norm_sq, Complex.ofReal_div, Complex.ofReal_pow] using
    summable_norm_cpow z hs

/-- Restriction to the domain of the positive-content decomposition. -/
theorem summable_nonzero (hs : 1 < s.re) :
    Summable (fun v : {p : ℤ × ℤ // p ≠ 0} ↦
      ((z.im : ℂ) / (‖(v.1.1 : ℂ) * (z : ℂ) + v.1.2‖ : ℂ) ^ 2) ^ s) :=
  (summable_norm_cpow z hs).comp_injective Subtype.val_injective

theorem term_zero (hs : 1 < s.re) :
    ((z.im : ℂ) / (‖(0 : ℂ) * (z : ℂ) + 0‖ : ℂ) ^ 2) ^ s = 0 := by
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
    exact (not_lt_of_ge zero_le_one) hs
  simp [Complex.zero_cpow hs0]

#print axioms norm_term
#print axioms summable_norm_cpow
#print axioms summable_normSq
#print axioms summable_nonzero
#print axioms term_zero

end GoldbachBelowTwo.Hydra051.NormSum60
