import Spectral24
import Local24
import V24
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
namespace R24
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
namespace Rebuild24
open R18.ClassicalTrace Spectral24 Small24 Packet24
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {X : ℍ → ℂ}

theorem bounded (A : Frame q true) (hk : CompactMod q X) (h : LocallyBounded A.J) :
    BoundedOn A.J X := by
  intro j N
  exact Unit24.joint_bound (fun t z => A.J.E j z (spectral t))
    ((Part06.eis_reg A j).mono fun _ ht => ht.2) (h j) X hk N

def Symmetric : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ A : Frame q true, LocallyBounded A.J ∧
    ∀ X : ℍ → ℂ, Space23.Good q X → Small q X → Recovers A.C A.J X

theorem local_norm (h : Symmetric) : Local24.LocalLaw := by
  intro q _
  obtain ⟨A,b,r⟩ := h q
  exact ⟨A.C,A.J,fun X hx hk => norm_of_bound A hx (bounded A hk.2 b) (r X hx hk)⟩

theorem symmetric_minus (h : Symmetric) : Frames21.Row true :=
  Local24.minus (local_norm h)
#print axioms bounded
#print axioms local_norm
#print axioms symmetric_minus
end Rebuild24
end R24
end GoldbachBelowTwo.Hydra051.Independent
