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
namespace Lemma08
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Only exceptional rows require a bound. At and above 1/4 the cutoff is automatic. -/
theorem gap (D : Original.Bases) :
    (∀ (q : ℕ) [NeZero q] (i : ℕ), (D q).ev i < 1 / 4 →
      Real.sqrt (1 / 4 - (D q).ev i) ≤ 7 / 64) ↔
    (∀ (q : ℕ) [NeZero q] (i : ℕ), (975 : ℝ) / 4096 ≤ (D q).ev i) := by
  constructor
  · intro h q inst i
    rcases lt_or_ge ((D q).ev i) (1 / 4) with he | hp
    · exact (B6.ks_sqrt_iff _).mp (h q i he)
    · exact le_trans (by norm_num : (975 : ℝ) / 4096 ≤ 1 / 4) hp
  · intro h q inst i _
    exact (B6.ks_sqrt_iff _).mpr (h q i)

#print axioms gap

/-- The chosen exceptional root lies on the negative imaginary axis. -/
theorem spec_im (a : ℝ) : (spec a).im = -Real.sqrt (1 / 4 - a) := by
  rcases lt_or_ge a (1 / 4) with he | hp
  · rw [spec, ite_eq_left he, Review207.Scalar216.theta]
    simp
  · rw [spec, ite_eq_right (not_lt.mpr hp), Complex.ofReal_im,
      Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hp), neg_zero]

#print axioms spec_im

/-- The same basis and row indices give the bound on the canonical parameter. -/
theorem gap_iff_abs_im (D : Original.Bases) :
    (∀ (q : ℕ) [NeZero q] (i : ℕ), (975 : ℝ) / 4096 ≤ (D q).ev i) ↔
    (∀ (q : ℕ) [NeZero q] (i : ℕ), |(spec ((D q).ev i)).im| ≤ 7 / 64) := by
  have row (a : ℝ) : (975 : ℝ) / 4096 ≤ a ↔ |(spec a).im| ≤ 7 / 64 := by
    rw [spec_im, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (B6.ks_sqrt_iff a).symm
  exact ⟨fun h q _ i => (row _).mp (h q i), fun h q _ i => (row _).mpr (h q i)⟩

#print axioms gap_iff_abs_im

end Lemma08
end R42
end GoldbachBelowTwo.Hydra051.Independent
