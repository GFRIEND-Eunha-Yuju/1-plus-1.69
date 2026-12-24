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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest


namespace M02
open Paper39 WitnessMove

/-- The holomorphic diagonal in the closed window is independent of the chosen bases. -/
theorem hol (D E : Original.Bases) (q : ℕ) [NeZero q] (N n : ℕ) (hN : 1 ≤ N) (hn : 0 < n) :
    R15.Ranges.H D q N n = R15.Ranges.H E q N n := by
  rcases eq_or_lt_of_le hN with rfl | _
  · rw [R15.Ranges.hol_zero, R15.Ranges.hol_zero]
  apply mul_left_cancel₀ (show 4 * Real.pi ≠ 0 by positivity)
  rw [← R15.Ranges.hol_scale D hn, ← R15.Ranges.hol_scale E hn]
  exact B5.invariant (NeZero.pos q) (B2.hol_of_area (D.atQ q).area)
    (B2.hol_of_area (E.atQ q).area) N hn

#print axioms hol
end M02
end R16
end GoldbachBelowTwo.Hydra051.Independent
