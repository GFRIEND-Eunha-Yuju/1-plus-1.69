import Z28U24
import Z28U42
import Z28U43
import Z28U44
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
namespace R28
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
namespace ArticlesR28
open R18.ClassicalTrace
/-- Match all level families on a common basis, with no choices depending on ε. -/
def Journal (D : Original.Bases) : Prop :=
  Lemma42.EstimateDI (Lemma42.hol128 D) ∧ Lemma42.EstimateDI (Lemma42.maass129 D) ∧
  Lemma44.FirstInfinity D ∧ Lemma44.ThirdInfinity (Exchange.canonical D) ∧
  Lemma24.Shared215 D ∧ R7.GRH ∧
  ∀ (q : ℕ) [NeZero q] (i : ℕ), (975 : ℝ) / 4096 ≤ (D q).ev i

def Six : Prop := Mixed18.SieveInfty ∧ Exchange.point ∧ Exchange.maa ∧
  Exchange.holomorphic ∧ Paper19.RightGRH ∧ Paper19.Gap

theorem use_all {D : Original.Bases} (u : Journal D) : Six := by
  obtain ⟨h,m,f,t,b,g,k⟩ := u
  obtain ⟨l,v⟩ := Lemma24.exchange_iff.mp ⟨D,b⟩
  exact ⟨Lemma42.sieveInfty_of_split D h m, Lemma44.point_of_infinity f t,
    l,v,Q17.grh_iff_half_plane.mp g,(Lemma43.gap_iff_scalar D).mpr k⟩

theorem align : Six ↔ ∃ D : Original.Bases, Journal D := by
  constructor
  · rintro ⟨s,r,m,h,g,k⟩
    obtain ⟨D,a,b⟩ := Lemma42.sieveInfty_iff_split.mp s
    obtain ⟨v,w⟩ := Exchange.point_on r D
    refine ⟨D,a,b,(Lemma44.first_iff D).mp v,(Lemma44.third_iff _).mp ?_,
      (Lemma24.shared_iff D).mpr ⟨Exchange.maa_on m D, Exchange.back D (Exchange.hol_on h D)⟩,
      Q17.grh_iff_half_plane.mpr g,(Lemma43.gap_iff_scalar D).mp k⟩
    exact w
  · rintro ⟨D,u⟩
    exact use_all u
#print axioms use_all
#print axioms align
end ArticlesR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
