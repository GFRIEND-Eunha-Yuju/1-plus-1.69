import EKPolynomial051
import EKEuler051

/-! # The polynomial identity for the actual zero-extended tests -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open scoped ContDiff
open Set Filter Topology
namespace GoldbachBelowTwo.Hydra051.EKLimit

/-- Extend only the positive part of the log cutoff, including zero in the zero branch. -/
def zeroCut (k : ℕ) (x : ℝ) : ℝ := if 0 < x then EKTest.cut k x else 0

theorem zeroCut_pos (k : ℕ) {x : ℝ} (hx : 0 < x) : zeroCut k x = EKTest.cut k x :=
  if_pos hx

/-- The same open interval of vanishing works for every nonpositive base point. -/
theorem zeroCut_eq_zero_of_lt (k : ℕ) {x : ℝ}
    (hx : x < Real.exp (-(2 * ((k : ℝ) + 1)))) : zeroCut k x = 0 := by
  by_cases hp : 0 < x
  · rw [zeroCut_pos k hp]
    apply EKTest.cut_eq_zero
    have hl : Real.log x < -(2 * ((k : ℝ) + 1)) :=
      Real.exp_lt_exp.mp ((Real.exp_log hp).trans_lt hx)
    linarith only [hl, neg_le_abs (Real.log x)]
  · exact if_neg hp

/-- Smoothness at zero comes from local vanishing, not from `Real.log` there. -/
theorem zeroCut_smooth (k : ℕ) : ContDiff ℝ ∞ (zeroCut k) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x
  · apply (EKTest.cut_smoothAt k hx).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy using zeroCut_pos k hy
  · have h : x < Real.exp (-(2 * ((k : ℝ) + 1))) :=
      (le_of_not_gt hx).trans_lt (Real.exp_pos _)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy using zeroCut_eq_zero_of_lt k hy

/-- Equality on the whole real line, so it can be rewritten under both derivatives. -/
theorem u_eq_cutTest_zeroCut (b : ℝ) (k : ℕ) :
    EKTest.u b k = cutTest b (zeroCut k) := by
  funext x
  by_cases hx : 0 < x
  · rw [EKTest.u_pos b k hx, cutTest, zeroCut_pos k hx]
    norm_num [Complex.ofReal_mul, Complex.ofReal_div]
  · rw [EKTest.u_nonpos b k (le_of_not_gt hx), cutTest, zeroCut, if_neg hx,
      Complex.ofReal_zero, mul_zero]

/-- Identify the integration-by-parts operator with the polynomial operator. -/
theorem P_eq_polyP : P = polyP := by
  have he : E = polyE (F := ℂ) := by
    funext f x
    exact (polyE_complex f x).symm
  funext f x
  rw [P, he, polyP]

/-- The transferred density on the open positive ray for every actual cutoff. -/
theorem transferred_eq (b : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    P (P (EKTest.u b k)) x / (x : ℂ) =
      (Real.sinh b : ℂ) / 8 * (Real.exp (-x * Real.cosh b) : ℂ) *
        (polyExpansion b (zeroCut k) x : ℂ) := by
  rw [P_eq_polyP, u_eq_cutTest_zeroCut]
  exact polyP_polyP_cutTest_div b (zeroCut_smooth k) hx

#print axioms zeroCut_smooth
#print axioms transferred_eq

end GoldbachBelowTwo.Hydra051.EKLimit
