import GroupingR29
import FanGreenR29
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
namespace R29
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
namespace BridgeR29
open R18.ClassicalTrace FanR29 R13.J01 R22.Cast22
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {J : Incident q} {σ B C : SL2R}
open UnitSignR27
def Law : Prop := ∀ (q : ℕ) [NeZero q], ∃ A : Frame q true,
    Nonempty (RawR27.Exterior A) ∧ TotalR26.Unique A

def construct {A : Frame q true} (b : RawR27.Exterior A) : HydraR28.Core A :=
  FanGreenR29.core b (Classical.choice (GroupingR29.fans A.J))

theorem to_core (d : Law) : HydraR28.Law := by
  intro q _
  obtain ⟨A,⟨b⟩,u⟩ := d q
  exact ⟨A,⟨construct b⟩,u⟩

theorem equiv : Law ↔ HydraR28.Law := by
  refine ⟨to_core,fun d q _ => ?_⟩
  obtain ⟨A,⟨e⟩,u⟩ := d q
  exact ⟨A,⟨e.b⟩,u⟩

theorem minus (d : Law) : Frames21.Row true := FrontR27.minus (HydraR28.fixed (to_core d))
#print axioms construct
#print axioms to_core
#print axioms equiv
#print axioms minus

theorem both (s : Mixed18.SieveInfty) (d : Law) (p : OneSign false) :
    R17.Printed.Mixed := by
  have r := of_row s (minus d)
  intro q _ b
  cases b
  · exact p q
  · exact r q

theorem concrete (s : Mixed18.SieveInfty) (d : Law) (p : OneSign false) :
    Concrete23 :=
  ((Anchor.iff_trace (Journals.sieve_iff.mp (Mixed18.sieve s))).mp (BridgeR29.both s d p)).2


#print axioms both
#print axioms concrete

end BridgeR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
