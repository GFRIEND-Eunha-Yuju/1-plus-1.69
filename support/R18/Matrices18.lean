import Frame18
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
namespace R18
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
namespace Matrices
/-- The matrix displayed at p. 149, just before §2.3, with the upper
right entry left variable. -/
def example149 (r s : ℕ) (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt (r:ℝ), a; (s:ℝ)*Real.sqrt (r:ℝ), (Real.sqrt (r:ℝ))⁻¹]

theorem determinant (r s : ℕ) (hr : 0 < r) (a : ℝ) :
    (example149 r s a).det = 1 - a*((s:ℝ)*Real.sqrt (r:ℝ)) := by
  have hx : Real.sqrt (r:ℝ) ≠ 0 := by positivity
  simp [example149,Matrix.det_fin_two,hx]

theorem only_zero (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (a : ℝ) :
    (example149 r s a).det = 1 ↔ a = 0 := by
  rw [determinant r s hr a, sub_eq_self, mul_eq_zero]
  have hx : (s:ℝ)*Real.sqrt (r:ℝ) ≠ 0 := by positivity
  simp [hx]

theorem printed_not_SL (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (example149 r s 1).det ≠ 1 :=
  fun e => one_ne_zero ((only_zero r s hr hs 1).mp e)

/-- The two charts actually used here meet the scaling-matrix condition
directly, including at level one. -/
theorem valid (q : ℕ) [NeZero q] (w : Bool) :
    IsScalingMatrix q 1 ∧ IsScalingMatrix q (TwoCusps.chart q w) := by
  have d : IsScalingMatrix q 1 := (charts (NeZero.pos q)).1
  exact ⟨d,by cases w; exact d; exact B7.scalingW (NeZero.pos q)⟩

#print axioms printed_not_SL
#print axioms valid
end Matrices
end R18
end GoldbachBelowTwo.Hydra051.Independent
