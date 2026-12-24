import RadialR39
import Z39U12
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
namespace DistR39
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open RepR39 StripR39 Reading23
variable {n : ℕ}

theorem separates (hn : 0 < n) (hx : Auto q X) :
    (∀ H, FoldPairs.test H → Reading23.pairing q X (Period21.series q n true H) = 0) ↔
    ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), hor q true n X y = 0 := by
  constructor
  · intro he
    apply Lemma12.distribution_zero_weighted (hor q true n X) (RadialR39.locally hn hx)
    intro g hg hc hs
    exact (RadialR39.integral hn hx g hg hc hs).2.symm.trans
      (he _ (Lemma10.rescale hn g hg hc hs))
  · intro he H hh
    rw [(unfold_l2 true hn hh hx).2]
    apply integral_eq_zero_of_ae
    exact he.mono fun y e => by simp [StripR39.weight,e]

theorem defect (C : Spatial.CuspBasis q) (hx : Space23.Good q X) (hn : 0 < n) :
    (∀ H, FoldPairs.test H →
      (∫ z, (X z - LimitR38.output C hx z) * conj (Period21.series q n true H z) ∂areaAt q) = 0) ↔
    ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), hor q true n (fun z => X z - version C hx z) y = 0 := by
  rw [← separates hn ((Auto.of_good hx).sub (RepR39.auto C hx))]
  apply forall_congr'
  intro H
  apply forall_congr'
  intro _
  apply iff_of_eq
  apply congrArg (fun a : ℂ => a = 0)
  unfold Reading23.pairing
  apply integral_congr_ae
  filter_upwards [agrees C hx] with z he
  simp only [he]

#print axioms separates
#print axioms defect
end DistR39
end R39
end GoldbachBelowTwo.Hydra051.Independent
