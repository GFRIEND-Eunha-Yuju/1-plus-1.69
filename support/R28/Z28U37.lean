import SeriesR28
import UnitGateR27
import GreenFrontR26
import FrontR25
import Front23
import Finish22
import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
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
namespace R28
open R27
open R26
open R25
open R24
open R23
open R22
open R21
open R20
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
namespace Lemma37
open SeriesR28 EKLimit

/-- Second product rule on the positive half-line, with second derivatives only at y. -/
theorem vprod (r f : ℝ → ℂ) (y : ℝ)
    (hr : ∀ t, 0 < t → DifferentiableAt ℝ r t)
    (hr2 : DifferentiableAt ℝ (deriv r) y)
    (hf : ∀ t, 0 < t → DifferentiableAt ℝ f t)
    (hf2 : DifferentiableAt ℝ (deriv f) y) (hy : 0 < y) :
    deriv (deriv (fun v ↦ r v * f v)) y =
      deriv (deriv r) y * f y + 2 * deriv r y * deriv f y + r y * deriv (deriv f) y := by
  have h : deriv (fun v ↦ r v * f v) =ᶠ[𝓝 y] (deriv r * f + r * deriv f) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact deriv_fun_mul (hr t ht) (hf t ht)
  rw [h.deriv_eq, deriv_add (hr2.mul (hf y hy)) ((hr y hy).mul hf2),
    deriv_mul hr2 (hf y hy), deriv_mul (hr y hy) hf2]
  ring

#print axioms vprod

/-- The square-root factor of the vertical profile is differentiable at positive heights. -/
theorem sqrt_hr (t : ℝ) (ht : 0 < t) :
    DifferentiableAt ℝ (fun v : ℝ ↦ (Real.sqrt v : ℂ)) t :=
  (Real.hasDerivAt_sqrt ht.ne').ofReal_comp.differentiableAt

#print axioms sqrt_hr

/-- Its derivative is also differentiable at every positive height. -/
theorem sqrt_hr2 (y : ℝ) (hy : 0 < y) :
    DifferentiableAt ℝ (deriv (fun v : ℝ ↦ (Real.sqrt v : ℂ))) y := by
  have h : ContDiffAt ℝ (1 + 1) (fun v : ℝ ↦ (Real.sqrt v : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y (Real.contDiffAt_sqrt hy.ne')
  exact (h.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero

#print axioms sqrt_hr2

/-- Constant complex factors commute with both derivatives at every real point. -/
theorem vprod_const (C : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    deriv (deriv (fun v ↦ C * f v)) y = C * deriv (deriv f) y := by
  rw [deriv_const_mul_field', deriv_const_mul_field]

#print axioms vprod_const

end Lemma37
end R28
end GoldbachBelowTwo.Hydra051.Independent
