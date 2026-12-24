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

namespace F14

variable {a : ℝ} {F : ℂ → ℂ}

/-- The Fourier phase preserves the integrand norm. This estimate works at any height. -/
theorem slice_le_avg (F : ℂ → ℂ) (y : ℝ) (n : ℤ) :
    ‖slice F n y‖ ≤ ∫ x in (0 : ℝ)..1, ‖atXY F x y‖ := by
  simpa only [slice, norm_mul, Kl.norm_eAdd, mul_one] using
    (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun x : ℝ => atXY F x y * eAdd (-(n : ℝ) * x)) (zero_le_one : (0 : ℝ) ≤ 1))

/-- A single bound for the horizontal L¹ averages controls all integer frequencies. -/
theorem slice_bound_of_avg {B : ℝ}
    (hB : ∀ y : ℝ, 0 < y → (∫ x in (0 : ℝ)..1, ‖atXY F x y‖) ≤ B) :
    ∀ n : ℤ, ∀ y : ℝ, 0 < y → ‖slice F n y‖ ≤ B :=
  fun n y hy => (slice_le_avg F y n).trans (hB y hy)

/-- The interval has length one, so the pointwise bound is also an average bound. -/
theorem avg_le_of_bound {B : ℝ}
    (hB : ∀ x y : ℝ, 0 < y → ‖atXY F x y‖ ≤ B) :
    ∀ y : ℝ, 0 < y → (∫ x in (0 : ℝ)..1, ‖atXY F x y‖) ≤ B := by
  intro y hy
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  simpa only [sub_zero, abs_one, mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (C := B) (f := fun x : ℝ => ‖atXY F x y‖)
      (fun x _ => by simpa only [norm_norm] using hB x y hy))

theorem slice_bound_uniform (data : ModeData a F) :
    ∃ B : ℝ, ∀ n : ℤ, ∀ y : ℝ, 0 < y → ‖slice F n y‖ ≤ B := by
  obtain ⟨B, hB⟩ := data.bound
  exact ⟨B, slice_bound_of_avg (avg_le_of_bound hB)⟩

theorem slice_bound (data : ModeData a F) (n : ℤ) :
    ∃ B : ℝ, ∀ y : ℝ, 0 < y → ‖slice F n y‖ ≤ B := by
  obtain ⟨B, hB⟩ := slice_bound_uniform data
  exact ⟨B, hB n⟩

#print axioms slice_le_avg
#print axioms slice_bound_of_avg
#print axioms avg_le_of_bound
#print axioms slice_bound_uniform
#print axioms slice_bound

end F14
end R9
end GoldbachBelowTwo.Hydra051.Independent
