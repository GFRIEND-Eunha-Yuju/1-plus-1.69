import Wave9
import Finish8
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace F16

open EKLimit

/-- The integrand after differentiating the real argument of K exactly `j` times. -/
def integrand (ν : ℂ) (j : ℕ) (x u : ℝ) : ℂ :=
  (Real.exp (-x * Real.cosh u) : ℂ) * Complex.cosh (ν * u) * (-(Real.cosh u : ℂ)) ^ j

/-- Signed moments over the same half-line as `besselK`. -/
def moment (ν : ℂ) (j : ℕ) (x : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), integrand ν j x u

theorem moment_zero (ν : ℂ) : moment ν 0 = besselK ν := by
  funext x
  simp only [moment, integrand, pow_zero, mul_one, besselK]

private theorem continuous_integrand (ν : ℂ) (j : ℕ) (x : ℝ) :
    Continuous (integrand ν j x) := by
  unfold integrand
  fun_prop

private theorem deriv_integrand (ν : ℂ) (j : ℕ) (x u : ℝ) :
    HasDerivAt (fun y ↦ integrand ν j y u) (integrand ν (j + 1) x u) x := by
  have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y * Real.cosh u))
      (Real.exp (-x * Real.cosh u) * (-Real.cosh u)) x := by
    simpa using ((hasDerivAt_id' x).neg.mul_const (Real.cosh u)).exp
  have h := (he.ofReal_comp.mul_const (Complex.cosh (ν * u))).mul_const
    ((-(Real.cosh u : ℂ)) ^ j)
  unfold integrand
  convert h using 1
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, pow_succ]
  ring

variable {ν : ℂ}

/-- The imaginary part of the order drops out, even on the boundary of the strip. -/
theorem norm_cosh_le (hν : |ν.re| ≤ 1) (u : ℝ) :
    ‖Complex.cosh (ν * u)‖ ≤ Real.cosh u := by
  refine le_trans (b := Real.cosh (ν * u).re) ?_ ?_
  · rw [Complex.cosh, norm_div, Complex.norm_ofNat, Real.cosh_eq]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (norm_add_le _ _).trans (by rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re])
  · rw [Real.cosh_le_cosh, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg u) hν

/-- A single zero-order K integrand with one extra power dominates the full strip
on the half-line `y ≥ a`. -/
private theorem integrand_le (hν : |ν.re| ≤ 1) (j : ℕ) {a y : ℝ} (hy : a ≤ y) (u : ℝ) :
    ‖integrand ν j y u‖ ≤ ‖kSlice 0 (j + 1) a u‖ := by
  have hc := (Real.cosh_pos u).le
  have he : Real.exp (-y * Real.cosh u) ≤ Real.exp (-a * Real.cosh u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hy) hc)
  simp only [integrand, kSlice, Complex.ofReal_zero, mul_zero, zero_mul, Complex.cosh_zero,
    mul_one, norm_mul, norm_pow, norm_neg, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_of_nonneg hc, pow_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul he (norm_cosh_le hν u) (norm_nonneg _) (Real.exp_pos _).le) (pow_nonneg hc j)

theorem int_moment (hν : |ν.re| ≤ 1) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (integrand ν j x) (Ioi (0 : ℝ)) := by
  exact (kSlice_integrable 0 (j + 1) hx).integrable.norm.mono'
    (continuous_integrand ν j x).aestronglyMeasurable
    (.of_forall (integrand_le hν j le_rfl))

theorem deriv_moment (hν : |ν.re| ≤ 1) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (moment ν j) (moment ν (j + 1) x) x := by
  have hs : Ioi (x / 2) ∈ 𝓝 x := Ioi_mem_nhds (half_lt_self hx)
  have hB := (kSlice_integrable 0 (j + 1 + 1) (half_pos hx)).integrable.norm
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := integrand ν j)
    (F' := integrand ν (j + 1)) hs
    (.of_forall fun y ↦ (continuous_integrand ν j y).aestronglyMeasurable)
    (int_moment hν j hx).integrable (continuous_integrand ν (j + 1) x).aestronglyMeasurable
    (.of_forall fun u _ hy ↦ integrand_le hν (j + 1) (le_of_lt hy) u)
    hB (.of_forall fun u y _ ↦ deriv_integrand ν j y u)).2

#print axioms moment
#print axioms moment_zero
#print axioms norm_cosh_le
#print axioms int_moment
#print axioms deriv_moment

end F16
end R9
end GoldbachBelowTwo.Hydra051.Independent
