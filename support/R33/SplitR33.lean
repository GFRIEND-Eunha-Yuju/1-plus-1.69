import BackR33
import SeparateR33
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
namespace R33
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
namespace SplitR33
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R28.Lemma42 R28.Lemma44
theorem iff_frame (A : Frame q true) :
    LowerR33.Remainder A.J ↔ SeedR33.Seed A.J ∧ OscR33.Small A.J :=
  ⟨fun h => ⟨BackR33.recover A h,OscR33.visible A h⟩,
    fun h => SeparateR33.recover _ h.1 h.2⟩

theorem iff_test (D : Original.Bases) : GroundR33.Test ↔ SeparateR33.Test := by
  refine ⟨?_,SeparateR33.toTest⟩
  intro t q _
  obtain ⟨h,u⟩ := t q
  obtain ⟨A,_,_,e⟩ := ClassicalTrace.realize (D q) (FixedR33.hol q)
    (FixedR33.area q) (FixedR33.incident q) true
  have k := iff_frame A
  rw [e] at k
  exact ⟨(k.mp h).1,(k.mp h).2,u⟩

variable (D : Original.Bases) (d : SeparateR33.Test) (p : FixedR33.Plus D)
    (a : EstimateDI (hol128 D)) (b : EstimateDI (maass129 D))
include d p a b
theorem data (w : FixedR33.Infinity D) : T17Data ∧ F07Data :=
  GroundR33.data D (SeparateR33.toTest d) p a b w
theorem concrete : Concrete23 := GroundR33.concrete D (SeparateR33.toTest d) p a b

variable (r : FirstInfinity D) (u : ThirdInfinity (Exchange.canonical D))
    (m : R28.Lemma24.Shared215 D) (g : R7.GRH)
    (k : ∀ (q : ℕ) [NeZero q] (i : ℕ), (975 : ℝ) / 4096 ≤ (D q).ev i)
include r u m g k
theorem target : ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  GroundR33.target D (SeparateR33.toTest d) p a b r u m g k
theorem exact_target :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) :=
  GroundR33.exact_target D (SeparateR33.toTest d) p a b r u m g k

#print axioms iff_frame
#print axioms iff_test
#print axioms data
#print axioms concrete
#print axioms target
#print axioms exact_target
end SplitR33
end R33
end GoldbachBelowTwo.Hydra051.Independent
