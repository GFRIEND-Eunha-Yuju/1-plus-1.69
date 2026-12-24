import Z37U19
import Z37U20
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
namespace SixR37
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R28.Lemma42 R28.Lemma44
/-- The bases here can be chosen independently. -/
def Hol : Prop := ∃ D : Original.Bases, EstimateDI (hol128 D)
def Maa : Prop := ∃ D : Original.Bases, EstimateDI (maass129 D)
def First : Prop := ∃ D : Original.Bases, FirstInfinity D
def Third : Prop := ∃ A : Exchange.Forms, ThirdInfinity A
def Moment : Prop := ∃ D : Original.Bases, R28.Lemma24.Shared215 D
def Gap : Prop := ∃ D : Original.Bases,
  ∀ (q : ℕ) [NeZero q] (i : ℕ), (975 : ℝ) / 4096 ≤ (D q).ev i

theorem sieve (a : Hol) (b : Maa) : Mixed18.SieveInfty := by
  obtain ⟨D,h⟩ := a
  obtain ⟨D',h'⟩ := b
  rw [Lemma20.independent_hol D D'] at h
  exact sieveInfty_of_split D' h h'

theorem gap (k : Gap) {v : ℝ} (he : Spatial.Eigen q v X) (hx : X ≠ 0) :
    (975 : ℝ) / 4096 ≤ v := by
  obtain ⟨D,h⟩ := k
  exact Lemma19.eigengap D h q he hx

theorem combine (a : Hol) (b : Maa) (r : First) (u : Third) (m : Moment)
    (g : R7.GRH) (k : Gap) : ArticlesR28.Six := by
  obtain ⟨ma,ho⟩ := R28.Lemma24.exchange_iff.mp m
  exact ⟨sieve a b,point_iff_infinity.mpr ⟨r,u⟩,ma,ho,Q17.grh_iff_half_plane.mp g,
    R28.Lemma43.gap_iff_exists_scalar.mpr k⟩

theorem equivalent :
    Hol ∧ Maa ∧ First ∧ Third ∧ Moment ∧ R7.GRH ∧ Gap ↔ ArticlesR28.Six := by
  refine ⟨fun ⟨a,b,r,u,m,g,k⟩ => combine a b r u m g k, ?_⟩
  rintro ⟨s,pt,ma,ho,g,k⟩
  obtain ⟨D,x,y⟩ := sieveInfty_iff_split.mp s
  obtain ⟨r,u⟩ := point_iff_infinity.mp pt
  exact ⟨⟨D,x⟩,⟨D,y⟩,r,u,R28.Lemma24.exchange_iff.mpr ⟨ma,ho⟩,
    Q17.grh_iff_half_plane.mpr g,R28.Lemma43.gap_iff_exists_scalar.mp k⟩
#print axioms sieve
#print axioms gap
#print axioms combine
#print axioms equivalent
end SixR37
end R37
end GoldbachBelowTwo.Hydra051.Independent
