import ColumnR36
import DiagR36
import Z36U18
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
namespace R36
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
namespace PaperR36
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open MixR36 FrameR36
/-- The one diagonal test. We factor out the choice of normalized constant. -/
def Diagonal (C : Spatial.CuspBasis q) : Prop :=
  ∀ F, FoldPairs.test F → White F → (∀ x, ‖F x‖ ≤ 1) →
    ∃ a : ℂ, Period21.sq q 1 false F =
      ColumnR36.total C (incident q) (Period21.series q 1 false F) a

/-- Diagonal instance of the full-line scalar Parseval formula on bounded
    compact-modulo-group functions. Its use below is conditional. -/
def DI314 (C : Spatial.CuspBasis q) : Prop :=
  ∃ a : ℂ, ∀ X : ℍ → ℂ, Measurable X → Space23.invariant q X → MemLp X 2 (areaAt q) →
    Bound23.Bdd X → Small24.CompactMod q X →
    Parse23.mass q X = ColumnR36.total C (incident q) X a

theorem use_di (C : Spatial.CuspBasis q) (h : DI314 C) : Diagonal C := by
  obtain ⟨a,he⟩ := h
  intro F hf _ _
  obtain ⟨hm,hi,hl,hb,hc,_⟩ := Lemma18.seed q hf
  exact ⟨a,he _ hm hi hl hb hc⟩

theorem iff_single (C : Spatial.CuspBasis q) : Diagonal C ↔ Single C := by
  constructor
  · intro h F hf hw hb
    obtain ⟨a,ha⟩ := h F hf hw hb
    exact (ColumnR36.equality C (Space23.seed q false one_pos hf) a).mpr ha
  · intro h F hf hw hb
    exact ⟨0,(ColumnR36.equality C (Space23.seed q false one_pos hf) 0).mp (h F hf hw hb)⟩

def Law (D : Original.Bases) : Prop := ∀ (q : ℕ) [NeZero q], Diagonal (D q)

theorem specialize (D : Original.Bases) (h : ∀ (q : ℕ) [NeZero q], DI314 (D q)) :
    Law D := fun q _ => use_di _ (h q)

theorem pack (D : Original.Bases) (h : Law D) : DiagR36.Law :=
  fun q _ => ⟨D q,(iff_single (D q)).mp (h q)⟩

#print axioms use_di
#print axioms iff_single
#print axioms specialize
#print axioms pack
end PaperR36
end R36
end GoldbachBelowTwo.Hydra051.Independent
