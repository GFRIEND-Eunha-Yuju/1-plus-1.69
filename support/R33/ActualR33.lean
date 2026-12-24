import FixedR33
import ModesR33
import ExplicitR33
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
namespace R33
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
namespace ActualR33
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open FixedR33 ExplicitR33
set_option maxHeartbeats 370000
theorem pointwiseJ (J : Incident q)
    (hc : ∀ j, Continuous (fun p : ℍ × ℝ ↦ J.E j p.1 (spectral p.2)))
    (j : J.ι) (z : ℍ) (t : ℝ) :
    RealizationR27.E J j t z =
      Regular60.E (ExplicitR33.index J j) z (spectral t) := by
  have e : (fun t => RealizationR27.E J j t z) =ᵐ[volume]
      (fun t => Regular60.E (ExplicitR33.index J j) z (spectral t)) :=
    (ExplicitR33.agree J j).mono (fun _ h => h z)
  have hz : Continuous (fun t : ℝ => (z,t)) := continuous_const.prodMk continuous_id
  have hv := (hc j).comp hz
  have hw := (GlobalR33.joint_E (ExplicitR33.index J j)).comp hz
  exact congrFun (Measure.eq_of_ae_eq e hv hw) t
theorem pointwise (q : ℕ) [NeZero q] (j : (incident q).ι) (z : ℍ) (t : ℝ) :
    RealizationR27.E (incident q) j t z =
      Regular60.E (ExplicitR33.index (incident q) j) z (spectral t) :=
  pointwiseJ (incident q) (FixedR33.properties q).2 j z t

theorem fourier (q : ℕ) [NeZero q] (j l : (incident q).ι) (y : ℝ) (n : ℤ) (t : ℝ) :
    AnalyticAt ℝ (fun u : ℝ =>
      ∫ x, FourierR26.osc (-x) n * RealizationR27.E (incident q) j u
        (ExplicitR33.curve (incident q) l y x) ∂CollarR26.dx) t := by
  simp only [pointwise]
  have hs : AnalyticAt ℝ spectral t :=
    (analyticAt_const (v := (1 / 2 : ℂ))).add
      ((Complex.ofRealCLM.analyticAt t).mul (analyticAt_const (v := Complex.I)))
  have h := ModesR33.regular (ExplicitR33.index (incident q) j) (ExplicitR33.curve (incident q) l y)
    (Lemma10.lineAt (incident q) l y) n t
  exact h.restrictScalars.comp hs

theorem eq_axis (q : ℕ) [NeZero q] :
    ExplicitR33.axis (incident q) = ExplicitR33.coeff (incident q) := by
  funext j l t
  simp only [ExplicitR33.axis,ExplicitR33.coeff,ExplicitR33.mean,pointwise]

theorem analytic (q : ℕ) [NeZero q] (j l : (incident q).ι) (t : ℝ) :
    AnalyticAt ℝ (ExplicitR33.axis (incident q) j l) t := by
  rw [eq_axis]
  exact ExplicitR33.analytic (incident q) j l t

#print axioms pointwiseJ
#print axioms pointwise
#print axioms fourier
#print axioms eq_axis
#print axioms analytic
end ActualR33
end R33
end GoldbachBelowTwo.Hydra051.Independent
