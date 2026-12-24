import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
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
namespace R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers

namespace R06

private lemma cosh_lower (v : ℝ) : 1 + v ^ 2 / 2 ≤ Real.cosh v := by
  have h : 0 ≤ |v| / 2 := by positivity
  have hs := pow_le_pow_left₀ h (Real.self_le_sinh_iff.mpr h) 2
  rw [div_pow, sq_abs] at hs
  have hc := Real.cosh_two_mul (|v| / 2)
  rw [show 2 * (|v| / 2) = |v| by ring, Real.cosh_abs] at hc
  linarith only [hs, hc, Real.cosh_sq_sub_sinh_sq (|v| / 2)]

/-- A Gaussian bound for the full-line kernel, uniform in the imaginary part of the order. -/
theorem norm_besselK_kernel_le (ν : ℂ) (y : ℝ) (hy : 0 < y) (v : ℝ) :
    ‖Complex.exp (-(y : ℂ) * Real.cosh v + ν * v)‖ ≤
      Real.exp (ν.re ^ 2 / y - y) * Real.exp (-(y / 4) * v ^ 2) := by
  have hlin : ν.re * v - y * v ^ 2 / 4 ≤ ν.re ^ 2 / y := by
    rw [le_div_iff₀ hy]
    linarith only [sq_nonneg (y * v - 2 * ν.re)]
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  linarith only [hlin, mul_le_mul_of_nonneg_left (cosh_lower v) hy.le]

/-- Absolute integrability of the full-line kernel for every complex order. -/
theorem integrable_besselK_kernel (ν : ℂ) (y : ℝ) (hy : 0 < y) :
    Integrable (fun v : ℝ ↦ Complex.exp (-(y : ℂ) * Real.cosh v + ν * v)) := by
  have hg := integrable_exp_neg_mul_sq (show 0 < y / 4 by positivity)
  refine (hg.const_mul (Real.exp (ν.re ^ 2 / y - y))).mono' ?_
    (Eventually.of_forall (norm_besselK_kernel_le ν y hy))
  exact (show Continuous (fun v : ℝ ↦ Complex.exp (-(y : ℂ) * Real.cosh v + ν * v))
    by fun_prop).aestronglyMeasurable

/-- Pair the two half-lines to recover the project's half-line definition of Bessel K. -/
theorem integral_besselK_kernel (ν : ℂ) (y : ℝ) (hy : 0 < y) :
    (∫ v : ℝ, Complex.exp (-(y : ℂ) * Real.cosh v + ν * v)) =
      2 * GoldbachBelowTwo.V7Port.Spectral.besselK ν y := by
  let F : ℝ → ℂ := fun v ↦ Complex.exp (-(y : ℂ) * Real.cosh v + ν * v)
  have hi : Integrable F := integrable_besselK_kernel ν y hy
  have hsplit : (∫ v : ℝ, F v) =
      (∫ v in Ioi (0 : ℝ), F (-v)) + ∫ v in Ioi (0 : ℝ), F v := by
    rw [integral_comp_neg_Ioi, neg_zero,
      ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hi.integrableOn hi.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  rw [hsplit, ← integral_add hi.comp_neg.integrableOn hi.integrableOn,
    GoldbachBelowTwo.V7Port.Spectral.besselK, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  dsimp only [F]
  rw [Real.cosh_neg, Complex.ofReal_neg, mul_neg, Complex.exp_add, Complex.exp_add,
    Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.cosh]
  ring

#print axioms norm_besselK_kernel_le
#print axioms integrable_besselK_kernel
#print axioms integral_besselK_kernel

end R06
end R20
end GoldbachBelowTwo.Hydra051.Independent
