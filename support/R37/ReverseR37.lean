import FreeR37
import Z37U16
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
namespace R37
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
namespace ReverseR37
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open ProjectR37 CatalogR37 FreeR37 Lemma08
def system (J : Incident q) : Catalog q :=
  ⟨J.ι,J.fin,J.σ,J.hs,J.hc,J.hi,J.E,J.cont,Lemma16.regular J⟩

def family (C : Spatial.CuspBasis q) (a : ℂ) : FreeR37.Family q where
  ι := ℕ
  φ := C.form
  orth := ⟨Lemma02.basis C, fun i j => by rw [C.gram]; split <;> simp_all⟩
  const := a
  series := system (incident q)

theorem tight (C : Spatial.CuspBasis q) (a : ℂ) (hx : Space23.Good q X) :
    total (family C a) X = ColumnR36.total C (incident q) X a := by
  rw [ColumnR36.match_sum C hx a]
  have hs := (TransferR37.transfer C hx (family C a).orth).1
  unfold total
  rw [Lemma11.remove (family C a).φ X hx (family C a).const hs,
    CatalogR37.continuous_eq _ C hx]
  congr 1
  exact tsum_congr fun i => congrArg (fun r : ℝ => r^2) (R36.Lemma11.disc C X i)

/-- Conversely the existential test needs no stronger input than a single chosen basis. -/
theorem iff_one (C : Spatial.CuspBasis q) : FreeR37.One q ↔ MixR36.Single C := by
  refine ⟨FreeR37.single C, fun h F hf hw hb => ?_⟩
  obtain ⟨a,ha⟩ := (PaperR36.iff_single C).mpr h F hf hw hb
  exact ⟨family C a,(ha.trans (tight C a (Space23.seed q false one_pos hf)).symm).le⟩

theorem exchange (C D : Spatial.CuspBasis q) : MixR36.Single C ↔ MixR36.Single D :=
  (iff_one C).symm.trans (iff_one D)
#print axioms tight
#print axioms iff_one
#print axioms exchange
end ReverseR37
end R37
end GoldbachBelowTwo.Hydra051.Independent
