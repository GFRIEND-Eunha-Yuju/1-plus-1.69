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
namespace R19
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

namespace Q04

/-- The fixed outer radius for the sample at A / j. -/
def rout (A : ℝ) (j : ℕ) : ℝ := A / ((j : ℝ) * ((j : ℝ) + 1)) / 2

variable {A : ℝ} {j : ℕ}

/-- The outer radius is positive for every positive index. -/
theorem rout_pos (hA : 0 < A) (hj : 0 < j) : 0 < rout A j := by
  unfold rout
  positivity

/-- The closed ball of this radius stays strictly to the right of zero. -/
theorem rout_lt_center (hA : 0 < A) (hj : 0 < j) : rout A j < A / (j : ℝ) := by
  rw [rout, div_mul_eq_div_div]
  have h : 1 < (j : ℝ) + 1 := lt_add_of_pos_left 1 (by exact_mod_cast hj)
  exact lt_trans (half_lt_self (by positivity)) (div_lt_self (by positivity) h)

/-- The real bump with inner radius equal to half the fixed outer radius. -/
def β (hA : 0 < A) (hj : 0 < j) : ContDiffBump (A / (j : ℝ)) :=
  ⟨rout A j / 2, rout A j, half_pos (rout_pos hA hj), half_lt_self (rout_pos hA hj)⟩

/-- The complex-valued test function obtained by casting the real bump. -/
def bumpC (hA : 0 < A) (hj : 0 < j) (y : ℝ) : ℂ := (β hA hj y : ℂ)

variable (hA : 0 < A) (hj : 0 < j)

/-- Casting to the complex numbers preserves the support bound. -/
theorem bumpC_tsupport :
    tsupport (bumpC hA hj) ⊆ Metric.closedBall (A / (j : ℝ)) (rout A j) := by
  change tsupport (bumpC hA hj) ⊆ Metric.closedBall (A / (j : ℝ)) (β hA hj).rOut
  rw [← (β hA hj).tsupport_eq]
  apply closure_mono
  intro y
  simp [Function.mem_support, bumpC]

/-- The cast bump is smooth with compact support in the positive half-line. -/
theorem bumpC_test : FoldPairs.test (bumpC hA hj) := by
  have sub := bumpC_tsupport hA hj
  refine ⟨R11.Sampling.real_smooth (β hA hj).contDiff,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) sub, ?_⟩
  intro y hy
  have t := sub hy
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at t
  exact show 0 < y by linarith only [t.1, rout_lt_center hA hj]

/-- The cast bump is pointwise real and nonnegative. -/
theorem bumpC_white : R11.Sampling.White (bumpC hA hj) :=
  fun _ ↦ ⟨(β hA hj).nonneg, rfl⟩

/-- The cast bump equals one at its center. -/
theorem bumpC_center : bumpC hA hj (A / (j : ℝ)) = 1 := by
  unfold bumpC
  rw [(β hA hj).one_of_mem_closedBall (Metric.mem_closedBall_self (β hA hj).rIn_pos.le),
    Complex.ofReal_one]

#print axioms rout
#print axioms rout_pos
#print axioms rout_lt_center
#print axioms β
#print axioms bumpC
#print axioms bumpC_tsupport
#print axioms bumpC_test
#print axioms bumpC_white
#print axioms bumpC_center

end Q04
end R19
end GoldbachBelowTwo.Hydra051.Independent
