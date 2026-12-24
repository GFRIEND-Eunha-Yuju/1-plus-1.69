import Printed13
import I14
import H13
import H18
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
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace K03

/-- Cauchy–Goursat on the rectangle with opposite corners `-R` and `R + a * I`,
with the two oriented vertical contributions written as one integral. -/
theorem integral_rectangle_wall_eq_zero (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    {a : ℝ} (ha : 0 ≤ a) (R : ℝ) :
    (∫ x : ℝ in -R..R, F x) - (∫ x : ℝ in -R..R, F ((x : ℂ) + a * Complex.I)) +
      Complex.I * (∫ y in (0 : ℝ)..a,
        (F ((R : ℂ) + y * Complex.I) - F ((-R : ℂ) + y * Complex.I))) = 0 := by
  have hi (z : ℂ) :
      IntervalIntegrable (fun y : ℝ ↦ F (z + y * Complex.I)) volume 0 a := by
    have hc : Continuous (fun y : ℝ ↦ F (z + y * Complex.I)) :=
      hF.continuous.comp (show Continuous (fun y : ℝ ↦ z + y * Complex.I) by fun_prop)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_sub (hi R) (hi (-R : ℂ)), mul_sub, ← add_sub_assoc]
  simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, smul_eq_mul]
    using Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (-R : ℂ)
      ((R : ℂ) + a * Complex.I) hF.differentiableOn

/-- Shift the real line up by `a * I` when the difference of the vertical sides tends to zero. -/
theorem integral_eq_integral_add_mul_I (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    {a : ℝ} (ha : 0 ≤ a) (f0 : Integrable (fun x : ℝ ↦ F x))
    (f1 : Integrable (fun x : ℝ ↦ F ((x : ℂ) + a * Complex.I)))
    (wall : Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..a,
      (F ((R : ℂ) + y * Complex.I) - F ((-R : ℂ) + y * Complex.I))) atTop (𝓝 0)) :
    (∫ x : ℝ, F x) = ∫ x : ℝ, F ((x : ℂ) + a * Complex.I) := by
  have h0 := intervalIntegral_tendsto_integral f0 tendsto_neg_atTop_atBot tendsto_id
  have h1 := intervalIntegral_tendsto_integral f1 tendsto_neg_atTop_atBot tendsto_id
  have hI : Tendsto (fun _ : ℝ ↦ Complex.I) atTop (𝓝 Complex.I) := tendsto_const_nhds
  have h := (h0.sub h1).add (hI.mul wall)
  rw [mul_zero, add_zero] at h
  exact sub_eq_zero.mp (tendsto_nhds_unique_of_forall h tendsto_const_nhds
    (integral_rectangle_wall_eq_zero F hF ha))

#print axioms integral_rectangle_wall_eq_zero
#print axioms integral_eq_integral_add_mul_I

end K03
end R14
end GoldbachBelowTwo.Hydra051.Independent
