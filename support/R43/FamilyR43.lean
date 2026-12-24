import WindowR43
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
namespace FamilyR43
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

def Base (p : SelectedR42.Selected true) : Original.Bases :=
  fun q _ => (p q).choose

def PointM (D : Original.Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      mc D q T n ≤ M * reduced q n T ε

def PointH (D : Original.Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      hc q (D.atQ q).H T n ≤ M * reduced q n T ε

def Moments (D : Original.Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      4 * Real.pi * hc q (D.atQ q).H T n ≤ C * ((q : ℝ) * T * n) ^ ε * T ^ 2 ∧
      mc D q T n / 4 ≤ C * ((q : ℝ) * T * n) ^ ε * T ^ 2 * (n : ℝ) ^ (2 * (7/64) : ℝ)

def KS (D : Original.Bases) : Prop :=
  ∀ (q : ℕ) [NeZero q] (i : ℕ), |(spec ((D q).ev i)).im| ≤ 7 / 64

variable (D : Original.Bases)
theorem sieve_h : DuoR42.Hol ↔ EstimateDI (holSum D) := by
  refine ⟨?_, fun h => ⟨D,h⟩⟩
  rintro ⟨E,h⟩
  rw [WindowR43.hol D E]
  exact h

theorem sieve_m : DuoR42.Maa ↔ EstimateDI (maaSum D) := by
  refine ⟨?_, fun h => ⟨D,h⟩⟩
  rintro ⟨E,h⟩
  rw [WindowR43.maa D E]
  exact h

theorem first : QuadR42.First ↔ PointM D :=
  ⟨fun h => Lemma15.mc_on h D, fun h => ⟨D,h⟩⟩

theorem third : QuadR42.Third ↔ PointH D := by
  refine ⟨fun h => Lemma16.hol_on h D,?_⟩
  intro h ε he
  obtain ⟨M,m,w⟩ := h ε he
  refine ⟨M,m,?_⟩
  intro q i T ht n hn
  rw [← Lemma16.hc_eq D q T hn]
  exact w q T ht n hn

theorem moment : QuadR42.Moment ↔ Moments D := by
  refine ⟨?_, fun h => ⟨D,h⟩⟩
  rintro ⟨E,h⟩ ε he
  obtain ⟨M,m,w⟩ := h ε he
  refine ⟨M,m,?_⟩
  intro q i T ht n hn
  rw [Lemma16.hc_eq D q T hn,← Lemma16.hc_eq E q T hn,Lemma15.mc_basis_eq D E q ht hn]
  exact w q T ht n hn

theorem gap : QuadR42.Gap ↔ KS D := by
  refine ⟨?_, fun h => ⟨D,h⟩⟩
  intro k
  apply (R42.Lemma08.gap_iff_abs_im D).mp
  intro q i j
  exact R37.SixR37.gap (QuadR42.gap_iff.mp k) ((D q).eig j) (GramR43.form_ne (D q) j)

#print axioms sieve_h
#print axioms sieve_m
#print axioms first
#print axioms third
#print axioms moment
#print axioms gap
end FamilyR43
end R43
end GoldbachBelowTwo.Hydra051.Independent
