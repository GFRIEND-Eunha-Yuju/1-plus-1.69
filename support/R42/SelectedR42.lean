import SourceR42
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
namespace R42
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
namespace SelectedR42
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

/-- One spectral system per level and chart suffices. Bases for different
charts are not required to agree, and no basis changes appear in this input. -/
def Selected (w : Bool) : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ (C : Spatial.CuspBasis q)
    (D : GermR42.SeriesData q) (H : HolData), B2.AreaHol q H ∧
  ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f, FoldPairs.test f →
    kloostermanSide q 1 (TwoCusps.chart q w) h (Kuz.signed b n) f =
      FormR42.rhs C D H w b h n f

theorem bases {w : Bool} (p : Selected w) : Nonempty Original.Bases :=
  ⟨fun q _ => (p q).choose⟩

theorem choose {w : Bool} (D : Original.Bases) (v : SourceR42.Formula w) : Selected w := by
  intro q inst
  obtain ⟨E⟩ := GermR42.available q
  exact ⟨D q,E,FixedR33.hol q,FixedR33.area q,v q (D q) E _ (FixedR33.area q)⟩

theorem row {w : Bool} (p : Selected w) (b : Bool)
    {h n : ℕ} (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test F) :
    GateR42.At q w b h n F := by
  obtain ⟨C,D,H,a,t⟩ := p q
  exact ⟨C,D,H,a,(GateR42.recover hh hn hf _).mpr (t b h n hh hn F hf)⟩

theorem fricke (p : Selected true) : GateR42.AtFricke :=
  fun _ _ b _ hn _ hf => row p b one_pos hn hf

theorem infinity (p : Selected false) : GateR42.AtInfinity :=
  fun _ _ _ b _ _ hh hn _ _ hf => row p b hh hn hf

theorem trace (p : Selected true) (s : Mixed18.SieveInfty) : Concrete23 :=
  WindowR42.trace (WindowR42.restrict (fricke p)) s

theorem transport (p : Selected true) (a : DuoR42.Hol) (b : DuoR42.Maa) :
    SourceR42.Formula true :=
  (SourceR42.iff_window a b).mpr (WindowR42.restrict (fricke p))

theorem transport_infinity (p : Selected false) (a : DuoR42.Hol) (b : DuoR42.Maa) :
    SourceR42.Formula false := by
  obtain ⟨B,s⟩ := GroundR42.sieve a b
  intro q inst C D H ha sg h n hh hn f hf
  obtain ⟨C₀,D₀,H₀,a₀,z₀⟩ := p q
  have t := (FormR42.identify C₀ D₀ a₀ false sg hh hn f).mp (z₀ sg h n hh hn f hf)
  have x := (R17.Printed.equation_iff _ _ _ _ _ _ _ _).mp t
  have y := (R16.Canon.change (Rotate.sieve B s) q C₀ C H₀ H (incident q) (incident q)
    a₀ ha sg hh hn hf).mp x
  exact (FormR42.identify C D ha false sg hh hn f).mpr
    ((R17.Printed.equation_iff _ _ _ _ _ _ _ _).mpr y)

theorem charts (a : DuoR42.Hol) (b : DuoR42.Maa) (w : Bool) :
    Selected w ↔ SourceR42.Formula w := by
  refine ⟨fun v => ?_, choose (GroundR42.sieve a b).choose⟩
  cases w
  · exact transport_infinity v a b
  · exact transport v a b

#print axioms transport_infinity
#print axioms charts

theorem iff_trace (a : DuoR42.Hol) (b : DuoR42.Maa) :
    Selected true ↔ Concrete23 := by
  refine ⟨fun p => trace p (GroundR42.sieve a b), ?_⟩
  intro v
  apply choose (GroundR42.sieve a b).choose
  intro q inst C D H ha sg h n hh hn f hf
  exact GroundR42.full a b v C D ha sg hh hn hf

theorem data (p : Selected true) (a : DuoR42.Hol) (b : DuoR42.Maa) (w : Selected false) :
    T17Data ∧ F07Data :=
  GroundR42.data (fricke p) a b (infinity w)

#print axioms bases
#print axioms choose
#print axioms row
#print axioms fricke
#print axioms infinity
#print axioms trace
#print axioms transport
#print axioms iff_trace
#print axioms data
variable (p : Selected true) (a : DuoR42.Hol) (b : DuoR42.Maa)
include p a b
variable (r : QuadR42.First) (u : QuadR42.Third) (m : QuadR42.Moment) (g : R7.GRH) (k : QuadR42.Gap)
include r u m g k

theorem target : ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨s,pt,ma,ho,gr,ks⟩ := QuadR42.combine a b r u m g k
  have mix := trace p s
  obtain ⟨l39,l38,m28,h28,ks⟩ := Sources24.estimates s pt ma ho ks mix
  exact Cut59.mixed23_b170 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (Sources24.dirichlet gr) ks

theorem exact_target :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  obtain ⟨s,pt,ma,ho,gr,ks⟩ := QuadR42.combine a b r u m g k
  have mix := trace p s
  obtain ⟨l39,l38,m28,h28,ks⟩ := Sources24.estimates s pt ma ho ks mix
  exact Cut59.exact_mixed23 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (Sources24.dirichlet gr) ks

#print axioms target
#print axioms exact_target
end SelectedR42
end R42
end GoldbachBelowTwo.Hydra051.Independent
