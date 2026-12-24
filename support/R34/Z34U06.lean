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
namespace R34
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
namespace Lemma06
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The normalized height depends only on the bottom row of the acting matrix. -/
theorem row (σ : SL2R) (x y : ℝ) (hy : 0 < y) :
    (σ • hpt x y hy : ℍ).im / y =
      ((ent σ 1 0 * x + ent σ 1 1)^2 + (ent σ 1 0 * y)^2)⁻¹ := by
  have hz : (hpt x y hy : ℂ) = (x : ℂ) + y * Complex.I := rfl
  have hi : (hpt x y hy).im = y := by
    change (hpt x y hy : ℂ).im = y
    rw [hz]
    simp
  rw [height_action, hi, hz, div_right_comm, div_self hy.ne', one_div, Complex.normSq_apply]
  simp [sq]

#print axioms row

/-- For heights at least one, the denominator is bounded below by its value at one. -/
theorem row_le_inv (σ : SL2R) (x y : ℝ) (hy : 1 ≤ y) (hc : ent σ 1 0 ≠ 0) :
    (σ • hpt x y (zero_lt_one.trans_le hy) : ℍ).im / y ≤
      ((ent σ 1 0 * x + ent σ 1 1)^2 + (ent σ 1 0)^2)⁻¹ := by
  rw [row, mul_pow]
  apply inv_anti₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr hc))
  exact add_le_add le_rfl (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hy))

#print axioms row_le_inv

/-- The normalized height for `y ≥ 1` is at most the height at `x + I`. -/
theorem row_le_one (σ : SL2R) (x y : ℝ) (hy : 1 ≤ y) (hc : ent σ 1 0 ≠ 0) :
    (σ • hpt x y (zero_lt_one.trans_le hy) : ℍ).im / y ≤
      (σ • hpt x 1 zero_lt_one : ℍ).im := by
  have h1 := row σ x 1 zero_lt_one
  rw [div_one, mul_one] at h1
  rw [h1]
  exact row_le_inv σ x y hy hc

#print axioms row_le_one

end Lemma06
end R34
end GoldbachBelowTwo.Hydra051.Independent
