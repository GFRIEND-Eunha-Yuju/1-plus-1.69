import SpectrumR44
import FinalR44
import CommonR43
import Operator10
import SelectedR42
import PhaseR42
import PairedR41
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
namespace R44
open R43
open R42
open R41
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
namespace JournalR44
open R33.FixedR33 R42.DuoR42 R42.QuadR42 R28.Lemma42 R28.Lemma44
open R10.Resolution
open scoped InnerProductSpace
variable {q : ℕ} [NeZero q] {h n : ℕ} {f : ℝ → ℂ} {w b : Bool}
set_option maxHeartbeats 680000

open SpectrumR44
def T23 (w : Bool) : Prop := ∃ (A : ListOfBases) (U : R18.Exchange.Forms),
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f, FoldPairs.test f →
    RawR44.geo q w b h n f = RawR44.disc (atlas A q) w b h n f + RawR44.waves q w b h n f +
      ∑' j : ℕ, FormR42.block q (U.H q) w b h n f (2*j+2)


/-- Pascadi 3.9, first two inequalities with independent choices of bases. -/
def DI : Prop := PapersR44.LargeH ∧
  ∃ A : ListOfBases, SieveR44.Large (SieveR44.maass (atlas A))

def First : Prop := ∃ A : ListOfBases, PointR44.L27 (PointR44.maa (atlas A))

def BHM : Prop := ∃ (A : ListOfBases) (U : R18.Exchange.Forms),
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      R18.Exchange.bhm (U.H q) ⌊T⌋₊ n ≤ C * ((q : ℝ) * T * n)^ε * T^2 ∧
      PointR44.maa (atlas A) q T n ≤ C * ((q : ℝ) * T * n)^ε * T^2 * (n:ℝ)^(2*(7/64) : ℝ)


theorem kuz (l : Weyl) (p : T23 w) : PapersR44.Trace w := by
  obtain ⟨A,U,h⟩ := p
  exact ⟨atlas A,U,resolve l A,h⟩

theorem sieve (l : Weyl) (d : DI) : PapersR44.LargeM := by
  obtain ⟨A,h⟩ := d.2
  exact ⟨atlas A,resolve l A,h⟩

theorem one (l : Weyl) (r : First) : PapersR44.PointM := by
  obtain ⟨A,h⟩ := r
  exact ⟨atlas A,resolve l A,h⟩

theorem mean (l : Weyl) (m : BHM) : PapersR44.Mean := by
  obtain ⟨A,U,h⟩ := m
  exact ⟨atlas A,U,resolve l A,h⟩

#print axioms kuz
#print axioms sieve
#print axioms one
#print axioms mean

variable (p : T23 true) (d : DI) (r : First) (u : PapersR44.PointH) (m : BHM)
variable (k : PapersR44.Gap) (l : Weyl) (g : R7.GRH)

include p d k l
theorem trace : Concrete23 := FinalR44.trace (kuz l p) d.1 (sieve l d) k

theorem data (v : T23 false) : T17Data ∧ F07Data :=
  FinalR44.data (kuz l p) d.1 (sieve l d) k (kuz l v)

include r u m g
theorem target : ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  FinalR44.target (kuz l p) d.1 (sieve l d) (one l r) u (mean l m) g k

theorem exact_target :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) :=
  FinalR44.exact_target (kuz l p) d.1 (sieve l d) (one l r) u (mean l m) g k

#print axioms trace
#print axioms data
#print axioms target
#print axioms exact_target
end JournalR44
end R44
end GoldbachBelowTwo.Hydra051.Independent
