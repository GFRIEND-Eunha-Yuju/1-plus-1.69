import Z39U01
import Z39U02
import Z39U06
import RepR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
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
namespace R39
open R38
open R37
open R36
open R35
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
namespace StripR39
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open RepR39 Unfold23
variable {n : ℕ}

theorem strip (b : Bool) (hn : 0 < n) (hh : FoldPairs.test H) (hx : Auto q X) :
    IntegrableOn (twisted q b n X H) Measure22.strip :=
  Lemma01.back_strip (Period21.valid (q:=q) b) (Lemma06.twisted_meas q b n hh hx.meas)
    (periodic hx.inv) (Unfold23.summable hx.inv hn hh) (Lemma02.tsum_norm b hn hh hx.inv hx.two)

def weight (q : ℕ) [NeZero q] (b : Bool) (n : ℕ) (X : ℍ → ℂ) (H : ℝ → ℂ) (y : ℝ) :=
  Reading23.hor q b n X y * conj (Period21.shape H n b y) / (y:ℂ)^2

theorem unfold_l2 (b : Bool) (hn : 0 < n) (hh : FoldPairs.test H) (hx : Auto q X) :
    Integrable (fun z => X z * conj (Period21.series q n b H z)) (areaAt q) ∧
    Reading23.pairing q X (Period21.series q n b H) =
      ∫ y in Ioi (0 : ℝ), weight q b n X H y := by
  have hs := strip b hn hh hx
  have hm := Lemma06.twisted_meas q b n hh hx.meas
  have e := from_strip (Period21.valid (q:=q) b) hm (periodic hx.inv)
    (Unfold23.summable hx.inv hn hh) hs
  simp_rw [Unfold23.sum hx.inv] at e
  refine ⟨e.1,e.2.trans ((Piece11.strip_integral _ hm hs).trans ?_)⟩
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  exact congrArg (fun a : ℂ => a / (y:ℂ)^2) (Reading23.horizontal q b n X H hy)

#print axioms strip
#print axioms unfold_l2
end StripR39
end R39
end GoldbachBelowTwo.Hydra051.Independent
