import GateR41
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
namespace GroundR41
open R18.ClassicalTrace
variable (d : GateR41.Law) (p : R37.Lemma18.Available)
include d p
theorem both (s : Mixed18.SieveInfty) : R17.Printed.Mixed :=
  CancelR38.both s (GateR41.cancel d p) (R37.Lemma18.plus p)
theorem trace (s : Mixed18.SieveInfty) : Concrete23 :=
  CancelR38.concrete s (GateR41.cancel d p) (R37.Lemma18.plus p)

variable (a : SixR37.Hol) (b : SixR37.Maa)
include a b

theorem data (w : R17.Printed.Same) : T17Data ∧ F07Data :=
  CancelR38.data (SixR37.sieve a b) (GateR41.cancel d p) (R37.Lemma18.plus p) w
theorem concrete : Concrete23 := trace d p (SixR37.sieve a b)

variable (r : SixR37.First) (u : SixR37.Third) (m : SixR37.Moment) (g : R7.GRH) (k : SixR37.Gap)
include r u m g k
theorem target : ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨s,pt,ma,ho,gr,ks⟩ := SixR37.combine a b r u m g k
  have mix := trace d p s
  obtain ⟨l39,l38,m28,h28,ks⟩ := Sources24.estimates s pt ma ho ks mix
  exact Cut59.mixed23_b170 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (Sources24.dirichlet gr) ks

theorem exact_target :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  obtain ⟨s,pt,ma,ho,gr,ks⟩ := SixR37.combine a b r u m g k
  have mix := trace d p s
  obtain ⟨l39,l38,m28,h28,ks⟩ := Sources24.estimates s pt ma ho ks mix
  exact Cut59.exact_mixed23 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (Sources24.dirichlet gr) ks

#print axioms both
#print axioms trace
#print axioms data
#print axioms concrete
#print axioms target
#print axioms exact_target
end GroundR41
end R41
end GoldbachBelowTwo.Hydra051.Independent
