import OneR43
import Z43U05
import Z43U08
import Z43U09
import Z43U10
import Z43U07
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
namespace ExtremalR43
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

open OneR43

def Read (q : ℕ) [NeZero q] (b : Bool) (n : ℕ) (f : ℝ → ℂ) (p : ℂ → Prop) : Prop :=
  ∃ (C : Spatial.CuspBasis q) (D : GermR42.SeriesData q) (H : HolData), B2.AreaHol q H ∧
    p (FormR42.rhs C D H true b 1 n f)

theorem evaluate (s : R7.Published.Sieve) (P : Article4.Pair q) (hn : 0 < n)
    (hf : FoldPairs.test f) {p : ℂ → Prop} (v : Read q b n f p) :
    p (mainValue P b 1 n f) := by
  obtain ⟨C,D,H,a,r⟩ := v
  rw [OneR43.side_eq C D a b one_pos hn,
    Lemma09.extract Proven.topa s P C H (incident q) a b one_pos hn hf] at r
  exact r

def Upper : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ), 0 < n → ∀ f, FoldPairs.test f →
    (∀ x, (f x).im = 0) → (∀ x, ‖f x‖ ≤ 2) → Kuz.geo q b 1 n f = OneR43.weight q →
    Read q b n f (fun z => ‖z‖ ≤ ‖OneR43.weight q‖)

def Lower : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ), 0 < n → ∃ g, FoldPairs.test g ∧ White g ∧
    (∀ x, ‖g x‖ ≤ 1) ∧ UnitAt q 1 n (OneR43.first q) g ∧
    Read q b n g (fun z => (OneR43.weight q).re ≤ z.re)

def Law := Upper ∧ Lower

theorem sharp (p : Law) (s : R7.Published.Sieve) (P : Article4.Pair q) (b : Bool)
    (hn : 0 < n) :
    ∃ g, FoldPairs.test g ∧ White g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ UnitAt q 1 n (OneR43.first q) g ∧
      mainValue P b 1 n g = OneR43.weight q := by
  obtain ⟨g,t,w,d,e,y⟩ := p.2 q b n hn
  have a := p.1 q b n hn g t (fun x => (w x).2)
    (fun x => (d x).trans (by norm_num : (1:ℝ) ≤ 2)) (OneR43.top b e)
  exact ⟨g,t,w,d,e,saturated (evaluate s P hn t y) (evaluate s P hn t a)⟩

theorem zero (p : Law) (s : R7.Published.Sieve) (P : Article4.Pair q)
    (hn : 0 < n) (hf : FoldPairs.test f) (hr : ∀ x, (f x).im = 0)
    (hz : Kuz.geo q b 1 n f = 0) : mainValue P b 1 n f = 0 := by
  obtain ⟨g,tg,wg,dg,eg,yg⟩ := sharp p s P b hn
  obtain ⟨δ,hδ,m⟩ := Lemma10.uniform_small hf tg dg
  have step (t : ℝ) (ht : |t| ≤ δ) :
      ‖(t:ℂ) * mainValue P b 1 n f + OneR43.weight q‖ ≤ ‖OneR43.weight q‖ := by
    obtain ⟨B,tx⟩ := m t ht
    have r := p.1 q b n hn _ tx (by
      intro x
      simp [Pi.smul_apply, (wg x).2, hr x]) B (by
        rw [R11.H10.geo_add q b 1 n (const_test _ hf) tg, R11.H10.geo_smul, hz, mul_zero, zero_add]
        exact OneR43.top b eg)
    rw [← yg, ← Lemma08.affine Proven.topa s P b one_pos hn hf tg, yg]
    exact evaluate s P hn tx r
  apply Lemma07.center (OneR43.weight q) _ hδ
  · simpa only [add_comm] using step δ (abs_of_pos hδ).le
  · simpa only [sub_eq_add_neg,add_comm,Complex.ofReal_neg,neg_mul] using
      step (-δ) (by rw [abs_neg,abs_of_pos hδ])

#print axioms evaluate
#print axioms sharp
#print axioms zero
end ExtremalR43
end R43
end GoldbachBelowTwo.Hydra051.Independent
