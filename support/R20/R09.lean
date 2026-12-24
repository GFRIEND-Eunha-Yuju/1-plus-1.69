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

namespace R09

/-- The triangle inequality reduces complex order to its real part. -/
private theorem norm_cosh_le_real (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
  have h := norm_add_le (Complex.exp z) (Complex.exp (-z))
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h
  rw [Complex.cosh, norm_div, Complex.norm_two, Real.cosh_eq]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- Continuity at a positive argument, with no restriction on the complex order. -/
theorem continuousAt_besselK (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (GoldbachBelowTwo.V7Port.Spectral.besselK ν) x := by
  have hdom := GoldbachBelowTwo.Spectral.R1b.MidFreq.integrableOn_besselKReal
    ν.re (x / 2) (half_pos hx)
  refine continuousAt_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun y t : ℝ ↦ (Real.exp (-y * Real.cosh t) : ℂ) * Complex.cosh (ν * t))
    (bound := fun t : ℝ ↦ Real.exp (-(x / 2) * Real.cosh t) * Real.cosh (ν.re * t))
    ?_ ?_ hdom ?_
  · exact Eventually.of_forall fun y ↦
      (show Continuous (fun t : ℝ ↦
        (Real.exp (-y * Real.cosh t) : ℂ) * Complex.cosh (ν * t)) by
        fun_prop).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (half_lt_self hx)] with y hy
    refine Eventually.of_forall fun t ↦ ?_
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (norm_nonneg _) (Real.exp_pos _).le
    · exact mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hy)) (Real.cosh_pos _).le
    · simpa [Complex.mul_re] using norm_cosh_le_real (ν * (t : ℂ))
  · exact Eventually.of_forall fun t ↦ by fun_prop

/-- The V7Port Bessel integral is continuous on the positive real axis for every order. -/
theorem continuousOn_besselK (ν : ℂ) :
    ContinuousOn (GoldbachBelowTwo.V7Port.Spectral.besselK ν) (Ioi (0 : ℝ)) :=
  fun _ hx ↦ (continuousAt_besselK ν hx).continuousWithinAt

#print axioms continuousAt_besselK
#print axioms continuousOn_besselK

end R09
end R20
end GoldbachBelowTwo.Hydra051.Independent
