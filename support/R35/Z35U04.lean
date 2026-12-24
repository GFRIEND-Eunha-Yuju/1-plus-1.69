import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
import FinalR28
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
namespace R35
open R34
open R33
open R32 R31
open R30
open R29
open R28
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
namespace Lemma04
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- On the unit interval, the squared mean norm is bounded by the mean squared norm. -/
theorem cauchy {F : ℝ → ℂ} (h : Continuous F) :
    (∫ x, ‖F x‖ ∂dx) ^ 2 ≤ ∫ x, ‖F x‖ ^ 2 ∂dx := by
  let a := ∫ x, ‖F x‖ ∂dx
  have hm : dx.real univ = 1 := by
    simp [Measure.real, R26.CollarR26.dx, Real.volume_Ioc]
  have hi : Integrable (fun x ↦ ‖F x‖) dx := h.norm.integrableOn_Ioc
  have hs : Integrable (fun x ↦ ‖F x‖ ^ 2) dx := (h.norm.pow 2).integrableOn_Ioc
  calc
    a ^ 2 = ∫ x, 2 * a * ‖F x‖ - a ^ 2 ∂dx := by
      rw [integral_sub (hi.const_mul (2 * a)) (integrable_const (a ^ 2)), integral_const_mul,
        integral_const, hm, one_smul]
      change a ^ 2 = 2 * a * a - a ^ 2
      ring
    _ ≤ ∫ x, ‖F x‖ ^ 2 ∂dx := by
      refine integral_mono ((hi.const_mul (2 * a)).sub (integrable_const (a ^ 2))) hs ?_
      intro x
      change 2 * a * ‖F x‖ - a ^ 2 ≤ ‖F x‖ ^ 2
      nlinarith only [sq_nonneg (‖F x‖ - a)]

#print axioms cauchy

end Lemma04
end R35
end GoldbachBelowTwo.Hydra051.Independent
