import NormR39
import Z39U25
import Z39U26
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
namespace FiniteR39
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open RepR39 NormR39
variable {n : ℕ}

def error (C : Spatial.CuspBasis q) (X : ℍ → ℂ) (n : ℕ) (H : ℝ → ℂ) (N : ℕ) : ℝ :=
  ∫ y in Ioi (0:ℝ), ‖truncation C X n H N y - StripR39.weight q true n X H y‖

def Tests (C : Spatial.CuspBasis q) (n : ℕ) : Prop :=
  ∀ F, FoldPairs.test F → ∀ H, FoldPairs.test H → ∀ ε : ℝ, 0 < ε →
    ∃ᶠ N in atTop, error C (Period21.series q 1 false F) n H N < ε

def Law : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n → ∃ C : Spatial.CuspBasis q, Tests C n

theorem full (C : Spatial.CuspBasis q) (hx : Space23.Good q X) (hn : 0 < n)
    (hm : Reading23.hor q true n X =ᵐ[volume.restrict (Ioi (0:ℝ))]
      Reading23.hor q true n (version C hx)) (hh : FoldPairs.test H) :
    Tendsto (error C X n H) atTop (𝓝 0) := by
  refine (NormR39.strong C hx hn hh).congr' (Eventually.of_forall fun N => ?_)
  unfold error
  apply integral_congr_ae
  filter_upwards [Lemma26.reweight hm H] with y e0
  simp only [e0]

theorem converse (C : Spatial.CuspBasis q) (hx : Space23.Good q X) (hn : 0 < n)
    (hf : ∀ H, FoldPairs.test H → ∀ ε : ℝ, 0 < ε → ∃ᶠ N in atTop, error C X n H N < ε) :
    Reading23.hor q true n X =ᵐ[volume.restrict (Ioi (0:ℝ))]
      Reading23.hor q true n (version C hx) := by
  apply Lemma26.unweight hn
  intro H hh
  exact (Lemma25.l1_freq (f := truncation C X n H)
    (fun N => Lemma24.weight_int hn hh (NormR39.packet_auto C hx N))
    (Lemma24.weight_int hn hh (RepR39.auto C hx)) (Lemma24.weight_int hn hh (Auto.of_good hx))
    (NormR39.strong C hx hn hh) (hf H hh)).symm

theorem iff_match (C : Spatial.CuspBasis q) (hn : 0 < n) :
    Tests C n ↔ ModeR39.Match C n := by
  constructor
  · intro h F hf
    exact converse C (Space23.seed q false one_pos hf) hn (h F hf)
  · intro h F hf H hh ε he
    exact ((full C (Space23.seed q false one_pos hf) hn (h F hf) hh).eventually
      (gt_mem_nhds he)).frequently

theorem iff_modes : Law ↔ ModeR39.Law := by
  constructor
  · intro h q _ n hn
    obtain ⟨C,hC⟩ := h q n hn
    exact ⟨C,(iff_match C hn).mp hC⟩
  · intro h q _ n hn
    obtain ⟨C,hC⟩ := h q n hn
    exact ⟨C,(iff_match C hn).mpr hC⟩

theorem equivalence : Law ↔ CancelR38.Law := iff_modes.trans ModeR39.equivalence

theorem cancel (d : Law) : CancelR38.Law := ModeR39.cancel (iff_modes.mp d)

theorem from_di (d : PaperR37.Law) (p : PositiveR37.Law) : Law :=
  iff_modes.mpr (ModeR39.from_di d p)

#print axioms full
#print axioms converse
#print axioms iff_match
#print axioms iff_modes
#print axioms equivalence
#print axioms cancel
#print axioms from_di
end FiniteR39
end R39
end GoldbachBelowTwo.Hydra051.Independent
