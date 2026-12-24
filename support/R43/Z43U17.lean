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
namespace Lemma17
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

open R28.Lemma42

/-- The same real square root covers both branches of the spectral parameter. -/
theorem abs_im_eq_sqrt (a : ℝ) :
    |(spec a).im| = Real.sqrt (1 / 4 - a) := by
  rw [R42.Lemma08.spec_im, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- This includes the endpoint of the normal spectrum. -/
theorem normal_zero {a : ℝ} (ha : 1 / 4 ≤ a) : |(spec a).im| = 0 := by
  rw [abs_im_eq_sqrt, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr ha)]

theorem normal_bound {a : ℝ} (ha : 1 / 4 ≤ a) : |(spec a).im| ≤ 7 / 64 := by
  rw [normal_zero ha]
  norm_num

/-- Every exceptional row lies in the closed window of height one. -/
theorem window_iff : R42.QuadR42.Gap ↔ ∃ D : Original.Bases,
    ∀ (q : ℕ) [NeZero q] (i : ℕ), i ∈ R28.Lemma42.windowDI D q 1 →
      (D q).ev i < 1 / 4 → |(spec ((D q).ev i)).im| ≤ 7 / 64 := by
  unfold R42.QuadR42.Gap
  apply exists_congr
  intro D
  constructor
  · intro h q inst i _ _
    exact h q i
  · intro h q inst i
    rcases lt_or_ge ((D q).ev i) (1 / 4) with he | hn
    · exact h q i (exceptionalDI D q (K := 1) le_rfl i he).1 he
    · exact normal_bound hn

/-- Sorted eigenvalues give the largest absolute imaginary part at index zero. -/
theorem le_first (D : Original.Bases) (q : ℕ) [NeZero q] (i : ℕ) :
    |(spec ((D q).ev i)).im| ≤ |(spec ((D q).ev 0)).im| := by
  rw [abs_im_eq_sqrt, abs_im_eq_sqrt]
  exact Real.sqrt_le_sqrt (sub_le_sub_left ((D q).sorted (Nat.zero_le i)) _)

/-- At each level the sole test is conditional on the first row being exceptional. -/
theorem first_iff : R42.QuadR42.Gap ↔ ∃ D : Original.Bases,
    ∀ (q : ℕ) [NeZero q], (D q).ev 0 < 1 / 4 →
      |(spec ((D q).ev 0)).im| ≤ 7 / 64 := by
  unfold R42.QuadR42.Gap
  apply exists_congr
  intro D
  constructor
  · intro h q inst _
    exact h q 0
  · intro h q inst i
    apply (le_first D q i).trans
    rcases lt_or_ge ((D q).ev 0) (1 / 4) with he | hn
    · exact h q he
    · exact normal_bound hn

/-- Even when row zero lies outside a nonempty window, all its entries then vanish. -/
theorem window_max (D : Original.Bases) (q : ℕ) [NeZero q]
    (hw : (windowDI D q 1).Nonempty) :
    (windowDI D q 1).sup' hw (fun i => |(spec ((D q).ev i)).im|) =
      |(spec ((D q).ev 0)).im| := by
  apply le_antisymm
  · exact Finset.sup'_le hw _ fun i _ => le_first D q i
  · rcases lt_or_ge ((D q).ev 0) (1 / 4) with he | hn
    · exact Finset.le_sup' (fun i => |(spec ((D q).ev i)).im|)
        (exceptionalDI D q (K := 1) le_rfl 0 he).1
    · rw [normal_zero hn]
      obtain ⟨i, hi⟩ := hw
      exact (abs_nonneg _).trans (Finset.le_sup' (fun j => |(spec ((D q).ev j)).im|) hi)

/-- Empty windows impose no condition and require no choice of a default maximum. -/
theorem finite_max_iff : R42.QuadR42.Gap ↔ ∃ D : Original.Bases,
    ∀ (q : ℕ) [NeZero q] (hw : (windowDI D q 1).Nonempty),
      (windowDI D q 1).sup' hw (fun i => |(spec ((D q).ev i)).im|) ≤ 7 / 64 := by
  rw [first_iff]
  apply exists_congr
  intro D
  constructor
  · intro h q inst hw
    rw [window_max D q hw]
    rcases lt_or_ge ((D q).ev 0) (1 / 4) with he | hn
    · exact h q he
    · exact normal_bound hn
  · intro h q inst he
    have hw : (windowDI D q 1).Nonempty :=
      ⟨0, (exceptionalDI D q (K := 1) le_rfl 0 he).1⟩
    rw [← window_max D q hw]
    exact h q hw

#print axioms abs_im_eq_sqrt
#print axioms normal_zero
#print axioms normal_bound
#print axioms window_iff
#print axioms le_first
#print axioms first_iff
#print axioms window_max
#print axioms finite_max_iff

end Lemma17
end R43
end GoldbachBelowTwo.Hydra051.Independent
