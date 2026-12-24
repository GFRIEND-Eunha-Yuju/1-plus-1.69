import LocationR30
import Z30U11
import Z30U12
import Z30U19
import Z30U20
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
namespace R30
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
namespace CoreR30
open R18.ClassicalTrace R29.FanR29 R27.AtlasR27
attribute [local instance] Incident.fin Packet24.finite_area CollarR26.finite_x
variable {q : ℕ} [NeZero q] {J : Incident q} (P : Fans J) {H : ℍ → ℂ}

open LocationR30
variable {P} (L : Locator P)
def base (N : ℕ) : Set ℍ := {z | (L.r z).2 ≤ (N:ℝ)}
theorem ms (N : ℕ) : MeasurableSet (base L N) := measurableSet_le L.mr.snd measurable_const

theorem criterion (N : ℕ) (i : Tile q) : ∀ᵐ w ∂volume.restrict ModularGroup.fd,
    i.val • w ∈ base L N ↔ w.im ≤ FanR29.height P (EdgeR27.level N) i := by
  filter_upwards [Lemma02.fdo_ae] with w hw
  unfold base
  simp only [mem_setOf_eq,L.at_tile i w hw]
  exact Lemma19.core_le (wid P i) (P.pos _) w N

theorem compact (N : ℕ) : ∃ K : Set ℍ, IsCompact K ∧
    ∀ᵐ z ∂areaAt q, (L.r z).2 ≤ (N:ℝ) → z ∈ K :=
  Lemma12.compact_core (FanR29.height P (EdgeR27.level N)) (base L N)
    (fun i => (criterion L N i).mono fun _ h => h.mp)

theorem tower (ha : Integrable H (areaAt q)) (N : ℕ) :
    (∫ z in base L N,H z ∂areaAt q) = StackR29.tower P H N :=
  Lemma11.tile_integral _ _ (ms L N) (criterion L N) ha

theorem difference (ha : Integrable H (areaAt q)) (N : ℕ) :
    (∫ z in {z | 0 < (L.r z).2 ∧ (L.r z).2 ≤ (N:ℝ)}, H z ∂areaAt q) =
      StackR29.tower P H N - StackR29.tower P H 0 := by
  rw [Lemma20.strip_diff ha _ L.mr.snd N,← tower L ha,← tower L ha]
  simp only [base,Nat.cast_zero]
#print axioms ms
#print axioms criterion
#print axioms compact
#print axioms tower
#print axioms difference
end CoreR30
end R30
end GoldbachBelowTwo.Hydra051.Independent
