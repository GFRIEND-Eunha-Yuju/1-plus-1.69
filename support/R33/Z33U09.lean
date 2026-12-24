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
namespace Lemma09
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The horizontal average is real analytic along the critical axis. -/
theorem agg {q : ℕ} [NeZero q] (i : IndexB q) (z : ℝ → ℍ)
    (hc : Continuous (fun p : ℝ × ℂ => Regular60.N i (z p.1) p.2)) (t : ℝ) :
    AnalyticAt ℝ (fun u : ℝ => ∫ x, Regular60.E i (z x) (spectral u) ∂CollarR26.dx) t := by
  have hN := Moments60.integral_entire (F := fun x ↦ Regular60.N i (z x)) hc
    (fun x ↦ (Regular60.numerator i).choose_spec.1 (z x))
  simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)] at hN
  have hQ := (hN.analyticAt (spectral t)).div ((Packet60.entire_D q).analyticAt _)
    (Regular60.denominator q t)
  have hs : AnalyticAt ℝ spectral t :=
    (analyticAt_const (v := (1 / 2 : ℂ))).add
      ((Complex.ofRealCLM.analyticAt t).mul (analyticAt_const (v := Complex.I)))
  change AnalyticAt ℝ (fun u : ℝ ↦
    ∫ x, Regular60.N i (z x) (spectral u) / Packet60.D q (spectral u) ∂CollarR26.dx) t
  simp_rw [MeasureTheory.integral_div]
  exact hQ.restrictScalars.comp hs

#print axioms agg

end Lemma09
end R33
end GoldbachBelowTwo.Hydra051.Independent
