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

namespace F13

/-- On one period, integration by parts and Parseval for the derivative give
absolute convergence of the coefficients. The frequency zero is immaterial here. -/
private theorem summable_coeff {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u)
    (hp : Function.Periodic u 1) :
    Summable (fourierCoeffOn (show (0 : ℝ) < 1 from zero_lt_one) u) := by
  have hd : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hL : MemLp (deriv u) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    apply (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mpr
    exact ((hd.norm.pow 2).intervalIntegrable 0 1).1
  have hs := (hasSum_sq_fourierCoeffOn zero_lt_one hL).summable
  let c : ℂ := -2 * Real.pi * Complex.I
  have hw : Summable (fun n : ℤ ↦ ‖1 / (c * n)‖ ^ 2) := by
    refine ((Real.summable_one_div_int_pow (p := 2) |>.mpr (by decide)).mul_left
      (‖c‖ ^ 2)⁻¹).congr ?_
    intro n
    rw [norm_div, norm_one, norm_mul c (n : ℂ), Complex.norm_intCast, div_pow,
      one_pow, mul_pow, sq_abs, one_div, one_div, mul_inv]
  have h10 : u 1 = u 0 := by simpa using hp 0
  refine Summable.of_norm_bounded_eventually (hw.add hs) ?_
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn
  rw [fourierCoeffOn_of_hasDerivAt zero_lt_one hn
    (fun x _ ↦ (hu.differentiable one_ne_zero x).hasDerivAt) (hd.intervalIntegrable 0 1)]
  simp only [h10, sub_self, mul_zero, Complex.ofReal_one, Complex.ofReal_zero,
    sub_zero, one_mul, zero_sub]
  rw [norm_mul, norm_neg]
  have bound (s t : ℝ) : s * t ≤ s ^ 2 + t ^ 2 := by
    nlinarith [sq_nonneg (s - t), sq_nonneg s, sq_nonneg t]
  exact bound _ _

/-- Fourier inversion on a horizontal line at a fixed positive height. -/
private theorem line_sum {a : ℝ} {F : ℂ → ℂ} (data : ModeData a F)
    (x y : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℤ ↦ slice F n y * eAdd ((n : ℝ) * x)) (atXY F x y) := by
  let u := fun t : ℝ ↦ atXY F t y
  have hu : ContDiff ℝ 1 u := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have hz : (t : ℂ) + (y : ℂ) * Complex.I ∈ R7.D18.U := by
      simpa [R7.D18.U] using hy
    have hF : ContDiffOn ℝ 1 F R7.D18.U := data.sm.of_le (by simp)
    exact (hF.contDiffAt (R7.D18.openU.mem_nhds hz)).comp t
      (show ContDiffAt ℝ 1 (fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * Complex.I) t from
        Complex.ofRealCLM.contDiff.contDiffAt.add contDiffAt_const)
  have hp : Function.Periodic u 1 := fun t ↦ data.per t y hy
  let g : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨hp.lift, continuous_coinduced_dom.mpr hu.continuous⟩
  have hg (t : ℝ) : g (t : AddCircle (1 : ℝ)) = atXY F t y := rfl
  have hs : Summable (fourierCoeff g) := by
    refine (summable_coeff hu hp).congr ?_
    intro n
    rw [fourierCoeffOn_eq_integral, sub_zero, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
    rfl
  have hc (n : ℤ) : fourierCoeff g n = slice F n y := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, one_div, inv_one, one_smul, zero_add, slice]
    congr 1
    funext t
    rw [smul_eq_mul, fourier_coe_apply, hg, mul_comm, eAdd]
    push_cast
    rw [div_one, mul_assoc]
  have H := has_pointwise_sum_fourier_series_of_summable hs (x : AddCircle (1 : ℝ))
  rw [hg] at H
  refine H.congr_fun fun n ↦ ?_
  rw [hc, smul_eq_mul, fourier_coe_apply, eAdd]
  push_cast
  rw [div_one, mul_assoc (2 * (Real.pi : ℂ) * Complex.I)]

/-- Reconstruct the paired expansion from the nonzero modes. -/
theorem reconstruct (a : ℝ) (r : ℤ → ℂ) (f : ℍ → ℂ)
    (data : ModeData a (f ∘ UpperHalfPlane.ofComplex))
    (modes : ∀ n : ℤ, n ≠ 0 → ∀ y : ℝ, 0 < y →
      slice (f ∘ UpperHalfPlane.ofComplex) n y = r n * radial a n y) :
    B9.Fourier (spec a) r f := by
  apply B9.fourier_of_signed (spec_sq a)
  intro w
  have H := line_sum data w.re w.im w.im_pos
  have hw : atXY (f ∘ UpperHalfPlane.ofComplex) w.re w.im = f w := by
    rw [atXY, Function.comp_apply, w.re_add_im, UpperHalfPlane.ofComplex_apply]
  rw [hw] at H
  refine H.congr_fun fun n ↦ ?_
  rw [B9.term_eq (spec_sq a)]
  by_cases hn : n = 0
  · subst n
    simp [mode150, slice, eAdd, data.mean _ w.im_pos]
  · rw [modes n hn _ w.im_pos, mode150, ite_eq_right hn, radial]

#check reconstruct
#print axioms reconstruct
end F13
end R9
end GoldbachBelowTwo.Hydra051.Independent
