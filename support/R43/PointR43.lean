import DeltaR43
import Z43U15
import Z43U16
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
namespace PointR43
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

open DeltaR43

def FirstTail : Prop := ∃ D : Original.Bases,
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      ¬ Near q n T ε → mc D q T n ≤ M * reduced q n T ε

def ThirdTail : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
      ¬ Near q n T ε → hc q (hol q) T n ≤ M * reduced q n T ε

theorem first_tail (r : QuadR42.First) : FirstTail := by
  obtain ⟨D,h⟩ := r
  refine ⟨D,?_⟩
  intro ε he
  obtain ⟨C,c,v⟩ := h ε he
  exact ⟨C,c,fun q _ T ht n hn _ => v q T ht n hn⟩

theorem third_tail (r : QuadR42.Third) : ThirdTail := by
  intro ε he
  obtain ⟨C,c,v⟩ := r ε he
  exact ⟨C,c,fun q _ T ht n hn _ => v q T ht n hn⟩

theorem first_full (b : DuoR42.Maa) (r : FirstTail) : QuadR42.First := by
  obtain ⟨D,h⟩ := r
  obtain ⟨E,u⟩ := b
  refine ⟨D,?_⟩
  intro ε he
  obtain ⟨C,c,v⟩ := h ε he
  obtain ⟨M,m,w⟩ := DeltaR43.maass u ε he
  refine ⟨max C M,c.trans_le (le_max_left _ _),?_⟩
  intro q inst T ht n hn
  have hn0 := DeltaR43.nonneg q n T ε ht
  by_cases l : Near q n T ε
  · rw [Lemma15.mc_basis_eq D E q ht hn]
    exact (w q T ht n hn l).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn0)
  · exact (v q T ht n hn l).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0)

theorem third_full (a : DuoR42.Hol) (u : ThirdTail) : QuadR42.Third := by
  obtain ⟨D,h⟩ := a
  intro ε he
  obtain ⟨C,c,v⟩ := u ε he
  obtain ⟨M,m,w⟩ := DeltaR43.holomorphic h ε he
  refine ⟨max C M,c.trans_le (le_max_left _ _),?_⟩
  intro q inst T ht n hn
  have hn0 := DeltaR43.nonneg q n T ε ht
  by_cases l : Near q n T ε
  · rw [← Lemma16.hc_eq D q T hn]
    exact (w q T ht n hn l).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn0)
  · exact (v q T ht n hn l).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0)

theorem maa_iff (b : DuoR42.Maa) : FirstTail ↔ QuadR42.First :=
  ⟨first_full b,first_tail⟩

theorem hol_iff (a : DuoR42.Hol) : ThirdTail ↔ QuadR42.Third :=
  ⟨third_full a,third_tail⟩

#print axioms maa_iff
#print axioms hol_iff
end PointR43
end R43
end GoldbachBelowTwo.Hydra051.Independent
