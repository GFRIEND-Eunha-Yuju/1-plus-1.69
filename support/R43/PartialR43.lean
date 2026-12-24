import PointR43
import MomentR43
import Z43U17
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
namespace R43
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
namespace PartialR43
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open R11.H10 R11.Sampling R11.Moves
variable {h n : ℕ} {b : Bool} {f g : ℝ → ℂ}

open R28.Lemma42 R28.Lemma44 R42.QuadR42 R42.DuoR42

def Bottom : Prop := ∃ D : Original.Bases, ∀ (q : ℕ) [NeZero q],
  (D q).ev 0 < 1 / 4 → |(spec ((D q).ev 0)).im| ≤ 7 / 64

theorem bottom_iff : Bottom ↔ QuadR42.Gap := Lemma17.first_iff.symm

theorem combine (a : DuoR42.Hol) (b : DuoR42.Maa) (r : PointR43.FirstTail)
    (u : PointR43.ThirdTail) (m : MomentR43.Tail) (g : R7.GRH) (k : Bottom) :
    ArticlesR28.Six := by
  have v := PointR43.first_full b r
  have w := PointR43.third_full a u
  exact QuadR42.combine a b v w (MomentR43.recover v w m) g (bottom_iff.mp k)

theorem ranges (q n : ℕ) [NeZero q] {T : ℝ} (hn : 1 ≤ n) :
    (MomentR43.Far q n T 1 → (q : ℝ) * T^4 < n) ∧
    (MomentR43.Far q n T (MomentR43.power n) → (q : ℝ) * T^4 < (n:ℝ)^(9/16 : ℝ)) := by
  constructor
  · intro h
    exact lt_of_not_ge fun le => (not_lt_of_ge (Lemma14.bhm_size_one le)) h
  · intro h
    exact lt_of_not_ge fun le => (not_lt_of_ge (Lemma14.bhm_size_weight hn le)) h

#print axioms bottom_iff
#print axioms combine
#print axioms ranges
end PartialR43
end R43
end GoldbachBelowTwo.Hydra051.Independent
