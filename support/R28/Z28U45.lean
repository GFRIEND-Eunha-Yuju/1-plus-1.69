import DeriveR28
import C3Green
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
namespace Lemma45
open PlaneR28
open R18.ClassicalTrace

/-- Smoothness of the current associated with the fixed direction `v`. -/
lemma current_sm (F G : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ F D18.U)
    (hg : ContDiffOn ℝ ∞ G D18.U) (v : ℂ) :
    ContDiffOn ℝ ∞ (fun w ↦ F w * conj (dir v G w) - dir v F w * conj (G w)) D18.U := by
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  exact (hf.mul (C.contDiff.comp_contDiffOn (sd hg v))).sub
    ((sd hf v).mul (C.contDiff.comp_contDiffOn hg))

/-- The two products of first derivatives cancel in the directional derivative. -/
lemma current_der (F G : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ F D18.U)
    (hg : ContDiffOn ℝ ∞ G D18.U) (v z : ℂ) (hz : z ∈ D18.U) :
    dir v (fun w ↦ F w * conj (dir v G w) - dir v F w * conj (G w)) z =
      F z * conj (dir v (dir v G) z) - dir v (dir v F) z * conj (G z) := by
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have d {H : ℂ → ℂ} (h : ContDiffOn ℝ ∞ H D18.U) : HasFDerivAt H (fderiv ℝ H z) z :=
    ((h.contDiffAt (D18.openU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hj := ((d hf).mul (C.hasFDerivAt.comp z (d (sd hg v)))).sub
    ((d (sd hf v)).mul (C.hasFDerivAt.comp z (d hg)))
  refine (congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) hj.fderiv).trans ?_
  change (F z * conj (dir v (dir v G) z) + conj (dir v G z) * dir v F z) -
    (dir v F z * conj (dir v G z) + conj (G z) * dir v (dir v F) z) = _
  ring

#print axioms current_sm
#print axioms current_der

end Lemma45
end R28
end GoldbachBelowTwo.Hydra051.Independent
