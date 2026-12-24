import MeanR41
import Z41U19
import RepR41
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
namespace R41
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
namespace GateR41
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open KernelR40 GateR40
variable {G : ℍ → ℂ}

def Approx (q : ℕ) [NeZero q] (G : ℍ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U : ℍ → ℂ, CuspR25.Smooth q U ∧
    eLpNorm (U - G) 2 (areaAt q) < ENNReal.ofReal ε

def Remaining (q : ℕ) [NeZero q] (G : ℍ → ℂ) : Prop :=
  (¬ ∃ a : ℂ, ∀ᵐ z ∂areaAt q, G z = a) ∧ ¬ Approx q G ∧
    (∀ K, Measurable K → Space23.invariant q K → G =ᵐ[areaAt q] K →
      Small24.CompactMod q K → MeanR41.All q K ∧ ¬ CuspR41.Regular K)

def Law : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n → ∀ o G,
    Silent q o G → Remaining q G → vanishes q false 1 G ∨ vanishes q true n G

theorem remaining (C : Spatial.CuspBasis q) (hg : Silent q o G)
    (hn : ¬ ∃ a : ℂ, ∀ᵐ z ∂areaAt q, G z = a) : Remaining q G := by
  refine ⟨hn, fun hd => hn ⟨0,Lemma19.dense hg hd⟩, ?_⟩
  intro K hm hi he hk
  have hK := RepR41.transport hg hm hi he
  exact ⟨MeanR41.all C hK hk,fun hs => hn ⟨0,he.trans (CuspR41.zero C hK hk hs)⟩⟩

theorem reduce (d : Law) (p : R37.Lemma18.Available) : GateR40.Law := by
  have D := (R37.Lemma18.bases p).some
  intro q _ n hn o G hg
  by_cases hc : ∃ a : ℂ, ∀ᵐ z ∂areaAt q, G z = a
  · obtain ⟨a,ha⟩ := hc
    refine Or.inl ((FirstR40.separates one_pos hg.auto).mp ?_)
    intro F hf
    exact R40.Lemma14.const_annihilates G _ (Space23.seed q false one_pos hf) a ha
  exact d q n hn o G hg (remaining (D q) hg hc)

theorem restrict (h : GateR40.Law) : Law :=
  fun q _ n hn o G hg _ => h q n hn o G hg

theorem iff_gate (p : R37.Lemma18.Available) : Law ↔ GateR40.Law :=
  ⟨fun d => reduce d p,restrict⟩

theorem cancel (d : Law) (p : R37.Lemma18.Available) : CancelR38.Law :=
  GateR40.cancel (reduce d p) p

theorem from_di (d : PaperR37.Law) (p : PositiveR37.Law) : Law :=
  restrict (PivotR40.from_di d p)

#print axioms remaining
#print axioms reduce
#print axioms restrict
#print axioms iff_gate
#print axioms cancel
#print axioms from_di

end GateR41
end R41
end GoldbachBelowTwo.Hydra051.Independent
