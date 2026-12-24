import CommonR43
import Operator10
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
namespace R44
open R43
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
namespace Lemma01

theorem norm_spec_sq (a : ℝ) : ‖spec a‖ ^ 2 = |a - 1 / 4| := by
  have hs : spec a ^ 2 = ((a - 1 / 4 : ℝ) : ℂ) := by
    push_cast
    linear_combination spec_sq a
  rw [← norm_pow, hs, Complex.norm_real, Real.norm_eq_abs]

theorem norm_spec (a : ℝ) : ‖spec a‖ = Real.sqrt |a - 1 / 4| := by
  rw [← norm_spec_sq, Real.sqrt_sq (norm_nonneg _)]

theorem ordinary {a : ℝ} (ha : 1 / 4 ≤ a) : ‖spec a‖ = Real.sqrt (a - 1 / 4) := by
  rw [norm_spec, abs_of_nonneg (sub_nonneg.mpr ha)]

theorem exceptional {a : ℝ} (ha : a < 1 / 4) : ‖spec a‖ = Real.sqrt (1 / 4 - a) := by
  rw [norm_spec, abs_sub_comm, abs_of_pos (sub_pos.mpr ha)]

/-- For positive eigenvalues the lower side of the absolute-value bound is automatic. -/
theorem cutoff {x a : ℝ} (hx : 1 ≤ x) (ha : 0 < a) :
    ‖spec a‖ ≤ Real.sqrt (x - 1 / 4) ↔ a ≤ x := by
  have hx' : 0 ≤ x - 1 / 4 := by linarith only [hx]
  rw [Real.le_sqrt (norm_nonneg _) hx', norm_spec_sq, abs_le]
  constructor
  · intro h
    linarith only [h.2]
  · intro h
    exact ⟨by linarith only [hx, ha], sub_le_sub h le_rfl⟩

#print axioms norm_spec_sq
#print axioms norm_spec
#print axioms ordinary
#print axioms exceptional
#print axioms cutoff

end Lemma01
end R44
end GoldbachBelowTwo.Hydra051.Independent
