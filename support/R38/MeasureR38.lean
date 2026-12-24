import CancelR38
import ErrorR38
import WeakR38
import Z38U19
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
namespace R38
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
namespace MeasureR38
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open LimitR38
theorem recovery (C : Spatial.CuspBasis q) (hx : Space23.Good q X)
    (hk : Small24.CompactMod q X) :
    WeakR38.Test C X ↔ Packet24.Recovers C (incident q) X := by
  refine ⟨fun h => ErrorR38.recovers C hx hk (WeakR38.lower C hx h),fun h ε he => ?_⟩
  exact (Lemma19.necessary X _ h.2 hx.two h.1 ε he).frequently

theorem criterion (C : Spatial.CuspBasis q) (hx : Space23.Good q X)
    (hk : Small24.CompactMod q X) :
    WeakR38.Test C X ↔ DefectR36.Lower C (incident q) X := by
  exact ⟨WeakR38.lower C hx,fun h => (recovery C hx hk).mpr (ErrorR38.recovers C hx hk h)⟩

theorem one (C : Spatial.CuspBasis q) :
    WeakR38.One C ↔ MixR36.Single C :=
  ⟨WeakR38.single C, fun h F hf hw hb =>
    (criterion C (Space23.seed q false one_pos hf) (Small24.seed q false one_pos hf).2).mpr
      (h F hf hw hb)⟩

theorem vanish (C : Spatial.CuspBasis q) (h : MixR36.Single C) (n : ℕ) :
    CancelR38.Null C n := by
  intro F hf H _
  have hz := (ErrorR38.identifies C (Space23.seed q false one_pos hf)
    (Small24.seed q false one_pos hf).2).mp (DiagR36.all C h F hf)
  refine integral_eq_zero_of_ae ?_
  exact hz.mono fun z he => by simp [he]

def Law : Prop := ∀ (q : ℕ) [NeZero q], ∃ C : Spatial.CuspBasis q, WeakR38.One C

theorem cancel (h : Law) : CancelR38.Law := by
  intro q _ n _
  obtain ⟨C,hC⟩ := h q
  exact ⟨C,vanish C (WeakR38.single C hC) n⟩

theorem from_di (d : PaperR37.Law) (p : PositiveR37.Law) : CancelR38.Law := by
  have b := (R37.Lemma18.bases (PositiveR37.printed p)).some
  intro q _ n _
  exact ⟨b q,vanish _ (FreeR37.single (b q) (PaperR37.use_di d q)) n⟩
#print axioms recovery
#print axioms criterion
#print axioms one
#print axioms vanish
#print axioms cancel
#print axioms from_di
end MeasureR38
end R38
end GoldbachBelowTwo.Hydra051.Independent
