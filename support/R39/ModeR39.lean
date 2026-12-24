import DistR39
import UniqueR39
import SliceR39
import Z39U20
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
namespace ModeR39
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open RepR39 Reading23
variable {n : ℕ}

def Match (C : Spatial.CuspBasis q) (n : ℕ) : Prop :=
  ∀ F (hf : FoldPairs.test F),
    hor q true n (Period21.series q 1 false F) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      hor q true n (version C (Space23.seed q false one_pos hf))

def Law : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n → ∃ C : Spatial.CuspBasis q, Match C n

theorem criterion (C : Spatial.CuspBasis q) (hx : Space23.Good q X) (hn : 0 < n) :
    (∀ H, FoldPairs.test H →
     (∫ z, (X z - LimitR38.output C hx z) * conj (Period21.series q n true H z) ∂areaAt q) = 0) ↔
      hor q true n X =ᵐ[volume.restrict (Ioi (0:ℝ))] hor q true n (version C hx) :=
  (DistR39.defect C hx hn).trans
    (Lemma20.residual_slices_zero_iff q n X (version C hx)
      (SliceR39.slices (Auto.of_good hx)) (SliceR39.slices (RepR39.auto C hx)))

theorem match_iff (C : Spatial.CuspBasis q) (hn : 0 < n) :
    Match C n ↔ CancelR38.Null C n := by
  exact forall_congr' fun F => forall_congr' fun hf =>
    (criterion C (Space23.seed q false one_pos hf) hn).symm

theorem cancel (h : Law) : CancelR38.Law := by
  intro q _ n hn
  obtain ⟨C,hC⟩ := h q n hn
  exact ⟨C,(match_iff C hn).mp hC⟩

theorem equivalence : Law ↔ CancelR38.Law := by
  refine ⟨cancel,fun h q _ n hn => ?_⟩
  obtain ⟨C,hC⟩ := h q n hn
  exact ⟨C,(match_iff C hn).mpr hC⟩

theorem from_di (d : PaperR37.Law) (p : PositiveR37.Law) : Law := by
  have b := (R37.Lemma18.bases (PositiveR37.printed p)).some
  intro q _ n _
  refine ⟨b q,fun F hf => ?_⟩
  have h := FreeR37.single (b q) (PaperR37.use_di d q)
  exact UniqueR39.identified _ (Space23.seed q false one_pos hf)
    ((ErrorR38.identifies _ _ (Small24.seed q false one_pos hf).2).mp
      (DiagR36.all (b q) h F hf)) true n

#print axioms criterion
#print axioms match_iff
#print axioms cancel
#print axioms equivalence
#print axioms from_di
end ModeR39
end R39
end GoldbachBelowTwo.Hydra051.Independent
