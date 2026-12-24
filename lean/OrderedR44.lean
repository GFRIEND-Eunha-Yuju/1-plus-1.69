import RawR44
import Z44U07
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
namespace OrderedR44
open R33.FixedR33 R42.DuoR42 R42.QuadR42 R28.Lemma42 R28.Lemma44
open R10.Resolution
open scoped InnerProductSpace
variable {q : ℕ} [NeZero q] {h n : ℕ} {f : ℝ → ℂ} {w b : Bool}
set_option maxHeartbeats 680000

open RawR44
variable (A : RawR44.Atlas) (W : RawR44.Count A) (k : RawR44.Gap A)

def perm (q : ℕ) [NeZero q] : ℕ ≃ (A q).ι :=
  (SpaceR44.order (A q) (W q) (k q)).choose

def bases : Original.Bases := fun q _ =>
  let F := A q
  let p := perm A W k q
  { ev := F.lam ∘ p
    form := F.form ∘ p
    positive := fun i => SpaceR44.pos F (k q) (p i)
    sorted := (SpaceR44.order F (W q) (k q)).choose_spec
    count := R10.Resolution.reindexed (SpaceR44.law F (W q) (k q)) p
    eig := fun i => Lemma07.eigen (F.eigen (p i))
    gram := SpaceR44.gram F p
    parseval := SpaceR44.parseval F p }

include W k in
theorem available : Nonempty Original.Bases := ⟨bases A W k⟩

theorem ks : FamilyR43.KS (bases A W k) :=
  fun q _ i => k q (perm A W k q i)

theorem mc_row (q : ℕ) [NeZero q] (i n : ℕ) :
    DuoR42.mode (bases A W k) q i n = RawR44.rho (A q) (perm A W k q i) false false n :=
  rfl

theorem discrete (q : ℕ) [NeZero q] (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    FormR42.disc (bases A W k q) w b h n f = RawR44.disc (A q) w b h n f := by
  unfold RawR44.disc
  rw [← (perm A W k q).tsum_eq]
  rfl

theorem finite_window (q : ℕ) [NeZero q] (T : ℝ) (v : (A q).ι → ℝ) :
    (∑ j ∈ windowDI (bases A W k) q T, v (perm A W k q j)) =
      ∑' i, if ‖spec ((A q).lam i)‖ ≤ T then v i else 0 :=
  Lemma05.sum_window (perm A W k q) (A q).lam T _
    (mem_windowDI (bases A W k) q T) v

#print axioms bases
#print axioms available
#print axioms ks
#print axioms mc_row
#print axioms discrete
#print axioms finite_window
end OrderedR44
end R44
end GoldbachBelowTwo.Hydra051.Independent
