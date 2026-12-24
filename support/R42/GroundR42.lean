import GateR42
import QuadR42
import PairedR41
import PublishedR40
import PublishedR39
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
namespace R42
open R41
open R40
open R39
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
namespace GroundR42
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open GateR42 DuoR42 QuadR42
theorem sieve (a : DuoR42.Hol) (b : DuoR42.Maa) : Mixed18.SieveInfty :=
  SixR37.sieve (hol_iff.mp a) (maa_iff.mp b)

theorem concrete (p : GateR42.AtFricke) (a : DuoR42.Hol) (b : DuoR42.Maa) : Concrete23 :=
  GateR42.trace p (sieve a b)

/-- Once the two DI bounds hold, a single Fricke first index controls the
full mixed formula, with arbitrary series, bases and nonzero frequencies. -/
theorem full (a : DuoR42.Hol) (b : DuoR42.Maa) (v : Concrete23)
    (C : Spatial.CuspBasis q) (D : GermR42.SeriesData q) {H : HolData}
    (ha : B2.AreaHol q H) (sg : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    (hf : FoldPairs.test F) :
    kloostermanSide q 1 (TwoCusps.chart q true) h (Kuz.signed sg n) F =
      FormR42.rhs C D H true sg h n F := by
  have s := sieve a b
  have z := (R16.Canon.mixed_chart s.choose s.choose_spec).mp v
  exact (FormR42.identify C D ha true sg hh hn F).mpr
    ((R17.Printed.equation_iff _ _ _ _ _ _ _ _).mpr
      (z q C H (incident q) ha sg h n hh hn F hf))

theorem iff_fricke (a : DuoR42.Hol) (b : DuoR42.Maa) : GateR42.AtFricke ↔ Concrete23 := by
  refine ⟨fun p => concrete p a b, ?_⟩
  intro v q inst sg n hn f hf
  let C := (sieve a b).choose q
  refine ⟨C,GateR42.fixed q,FixedR33.hol q,FixedR33.area q,?_⟩
  exact (GateR42.recover one_pos hn hf _).mpr
    (full a b v C (GateR42.fixed q) (area q) sg one_pos hn hf)

theorem data (p : GateR42.AtFricke) (a : DuoR42.Hol) (b : DuoR42.Maa) (w : GateR42.AtInfinity) :
    T17Data ∧ F07Data := by
  have s := sieve a b
  have di := Journals.sieve_iff.mp (Mixed18.sieve s)
  exact R17.Cited.data ⟨s.choose,di s.choose⟩ (GateR42.mixed p) (GateR42.same w)
#print axioms concrete
#print axioms full
#print axioms iff_fricke
#print axioms data

end GroundR42
end R42
end GoldbachBelowTwo.Hydra051.Independent
