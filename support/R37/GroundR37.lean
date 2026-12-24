import FreeR37
import SixR37
import Z37U18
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
namespace GroundR37
open R18.ClassicalTrace
variable (d : FreeR37.Law) (p : Lemma18.Available)
include d p

theorem diagonal : DiagR36.Law :=
  FreeR37.pack (Lemma18.bases p).some d

theorem minus : Frames21.Row true := DiagR36.minus (diagonal d p)
theorem both (s : Mixed18.SieveInfty) : Printed.Mixed :=
  FinBridgeR36.both s (diagonal d p) (Lemma18.plus p)
theorem trace (s : Mixed18.SieveInfty) : Concrete23 :=
  FinBridgeR36.concrete s (diagonal d p) (Lemma18.plus p)

variable (a : SixR37.Hol) (b : SixR37.Maa)
include a b

theorem data (w : Printed.Same) : T17Data ∧ F07Data :=
  RootR36.data (SixR37.sieve a b) (diagonal d p) (Lemma18.plus p) w
theorem concrete : Concrete23 := trace d p (SixR37.sieve a b)

variable (r : SixR37.First) (u : SixR37.Third) (m : SixR37.Moment) (g : R7.GRH) (k : SixR37.Gap)
include r u m g k

theorem target : ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨s,pt,ma,ho,gr,ks⟩ := SixR37.combine a b r u m g k
  exact RootR36.target s (diagonal d p) (Lemma18.plus p) pt ma ho gr ks

theorem exact_target :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  obtain ⟨s,pt,ma,ho,gr,ks⟩ := SixR37.combine a b r u m g k
  exact RootR36.target_exact s (diagonal d p) (Lemma18.plus p) pt ma ho gr ks

#print axioms diagonal
#print axioms minus
#print axioms both
#print axioms trace
#print axioms concrete
#print axioms data
#print axioms target
#print axioms exact_target
end GroundR37
end R37
end GoldbachBelowTwo.Hydra051.Independent
