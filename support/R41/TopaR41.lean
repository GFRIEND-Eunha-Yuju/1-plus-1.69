import SignsR41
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
namespace TopaR41
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open SignsR41 R17.Printed
variable {w : Bool} {h n : ℕ}

/-- The two signed formulas for a single test. The bases and phases may be
chosen independently. Neither input includes a diagonal Parseval identity. -/
def Both (q : ℕ) [NeZero q] (w : Bool) (h n : ℕ) (f : ℝ → ℂ) : Prop :=
  (∃ (P : SignsR41.Pair q w false h n) (B : Blocks q w h n), Positive P B f) ∧
    ∃ P : SignsR41.Pair q w true h n, Negative P f

def AtFricke : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n → ∀ f, FoldPairs.test f → Both q true 1 n f

def AtInfinity : Prop :=
  ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (h n : ℕ), 0 < h → 0 < n →
    Rows14.supported q h → ∀ f, FoldPairs.test f → Both q false h n f

theorem row (hf : Both q w h n F) (b : Bool) : Printed.InstanceAt q w b h n F := by
  cases b
  · obtain ⟨P,B,hP⟩ := hf.1
    exact ⟨P.C,B.H,P.J,B.hol,(SignsR41.plus P B F).mp hP⟩
  · obtain ⟨P,hP⟩ := hf.2
    exact ⟨P.C,FixedR33.hol q,P.J,FixedR33.area q,(SignsR41.minus P _ F).mp hP⟩

theorem mixed (p : AtFricke) : R17.Printed.Mixed :=
  fun q _ b n hn _ f hf _ _ => row (p q n hn f hf) b

theorem same (w : AtInfinity) : R17.Printed.Same :=
  fun q _ hq b h n hh hn hs _ f hf _ _ => row (w q hq h n hh hn hs f hf) b

theorem trace (p : AtFricke) (s : Mixed18.SieveInfty) : Concrete23 :=
  ((Anchor.iff_trace (Journals.sieve_iff.mp (Mixed18.sieve s))).mp (mixed p)).2

theorem data (p : AtFricke) (a : SixR37.Hol) (b : SixR37.Maa) (w : AtInfinity) :
    T17Data ∧ F07Data := by
  have s := SixR37.sieve a b
  have di := Journals.sieve_iff.mp (Mixed18.sieve s)
  exact R17.Cited.data ⟨s.choose,di s.choose⟩ (mixed p) (same w)

theorem concrete (p : AtFricke) (a : SixR37.Hol) (b : SixR37.Maa) : Concrete23 :=
  trace p (SixR37.sieve a b)

#print axioms row
#print axioms mixed
#print axioms same
#print axioms trace
#print axioms data
#print axioms concrete

end TopaR41
end R41
end GoldbachBelowTwo.Hydra051.Independent
