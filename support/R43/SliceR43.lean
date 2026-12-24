import RecoverR43
import Z43U19
import Z43U20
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
namespace SliceR43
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

open ExtremalR43

def Two (q n : ℕ) (c : AdmC q) (f : ℝ → ℂ) : Prop :=
  ∀ d : AdmC q, d ≠ OneR43.first q → d ≠ c → R11.H10.cutoff q 1 n f d = 0

def mass (q : ℕ) (b : Bool) (n : ℕ) (c : AdmC q) (f : ℝ → ℂ) : ℂ :=
  ∑ d ∈ ({OneR43.first q,c} : Finset (AdmC q)), R11.H10.geoTerm q b 1 n f d

theorem finite (b : Bool) {c : AdmC q} (r : Two q n c f) :
    Kuz.geo q b 1 n f = mass q b n c f := by
  rw [geo_eq_tsum]
  apply tsum_eq_sum
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton,not_or] at hd
  rw [R11.H10.geoTerm,r d hd.1 hd.2,mul_zero]

theorem affine {c : AdmC q} (r : Two q n c f) (v : Two q n c g) (z : ℂ) :
    Two q n c (z • f + g) := by
  intro d hd he
  change z * R11.H10.cutoff q 1 n f d + R11.H10.cutoff q 1 n g d = 0
  rw [r d hd he,v d hd he,mul_zero,zero_add]

theorem unit {c : AdmC q} (r : UnitAt q 1 n c f) : Two q n c f := by
  intro d _ he
  rw [r d, if_neg he]

theorem one (c : AdmC q) (r : UnitAt q 1 n (OneR43.first q) g) : Two q n c g := by
  intro d hd _
  rw [r d, if_neg hd]

/-- No prescribed sharp constant or rate of uniformity in q,n,b,c. -/
def Bounded : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ), 0 < n → ∀ c : AdmC q, ∃ B : ℝ,
    ∀ f, FoldPairs.test f → (∀ x, (f x).im = 0) → Two q n c f →
    mass q b n c f = OneR43.weight q → Read q b n f (fun z => ‖z‖ ≤ B)

def Calibrated : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ), 0 < n →
    ∃ g, FoldPairs.test g ∧ White g ∧ UnitAt q 1 n (OneR43.first q) g ∧
      Read q b n g (fun z => z = OneR43.weight q)

def Input := Bounded ∧ Calibrated

theorem rigid {z d : ℂ} {B : ℝ} (h : ∀ t : ℝ, ‖(t:ℂ) * d + z‖ ≤ B) : d = 0 := by
  by_contra e
  have hd := norm_pos_iff.mpr e
  have hB : 0 ≤ B := (norm_nonneg _).trans (h 0)
  let t := (B + ‖z‖ + 1) / ‖d‖
  have ht : 0 < t := by unfold t; positivity
  have k := (norm_sub_le ((t:ℂ) * d + z) z).trans (add_le_add (h t) (le_refl ‖z‖))
  rw [add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,
    show t * ‖d‖ = B + ‖z‖ + 1 from div_mul_cancel₀ _ hd.ne'] at k
  linarith

theorem vanish (p : Bounded) (s : R7.Published.Sieve) (P : Article4.Pair q)
    (hn : 0 < n) (hf : FoldPairs.test f) (hr : ∀ x, (f x).im = 0)
    {c : AdmC q} (r : Two q n c f) (hz : Kuz.geo q b 1 n f = 0) :
    mainValue P b 1 n f = 0 := by
  obtain ⟨g,tg,wg,eg,_,_⟩ := OneR43.peak (q:=q) hn
  obtain ⟨B,m⟩ := p q b n hn c
  apply rigid (B:=B) (z:=mainValue P b 1 n g)
  intro t
  have two := affine r (one c eg) (t:ℂ)
  obtain ⟨tx,gx⟩ := Lemma18.affine_test (q:=q) (h:=1) (n:=n) b hf tg (t:ℂ)
  rw [← Lemma08.affine Proven.topa s P b one_pos hn hf tg]
  exact evaluate s P hn tx (m _ tx (by
    intro x; simp [Pi.smul_apply, (wg x).2, hr x]) two (by
      rw [← finite b two,gx,hz,mul_zero,zero_add,OneR43.top b eg]))

#print axioms finite
#print axioms affine
#print axioms rigid
#print axioms vanish
end SliceR43
end R43
end GoldbachBelowTwo.Hydra051.Independent
