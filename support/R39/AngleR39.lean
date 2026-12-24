import Z39U19
import ModeR39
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
namespace AngleR39
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open RepR39 Reading23
def coefficient (q : ℕ) [NeZero q] (n : ℕ) (X : ℍ → ℂ) (y : ℝ) (hy : 0 < y) :=
  ∫ x in (0:ℝ)..1, X (Period21.chart q true • hpt x y hy) * eAdd ((n:ℝ) * x)

theorem sign (q : ℕ) [NeZero q] (n : ℕ) (X : ℍ → ℂ) (y : ℝ) (hy : 0 < y) :
    hor q true n X y = coefficient q n X y hy := by
  rw [Lemma19.hor_interval q true n X y hy]
  simp [coefficient,Kuz.signed]

theorem precise (C : Spatial.CuspBasis q) (hx : Space23.Good q X)
    {n : ℕ} (hn : 0 < n) :
    (∀ H, FoldPairs.test H →
     (∫ z, (X z - LimitR38.output C hx z) * conj (Period21.series q n true H z) ∂areaAt q) = 0) ↔
     ∀ᵐ y ∂volume, ∀ hy : 0 < y, coefficient q n X y hy = coefficient q n (version C hx) y hy := by
  rw [ModeR39.criterion C hx hn,Filter.EventuallyEq,ae_restrict_iff' measurableSet_Ioi]
  apply eventually_congr
  filter_upwards with y
  exact forall_congr' fun hy => by rw [sign q n X y hy,sign q n (version C hx) y hy]

#print axioms sign
#print axioms precise
end AngleR39
end R39
end GoldbachBelowTwo.Hydra051.Independent
