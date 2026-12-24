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

namespace Q03

/-- Only finitely many positive indices give a point in a compact subset of the positive ray. -/
theorem finite_div_mem_compact {A : ℝ} (hA : 0 < A) {K : Set ℝ}
    (hK : IsCompact K) (hpos : K ⊆ Set.Ioi (0 : ℝ)) :
    Set.Finite {j : ℕ | 0 < j ∧ A / (j : ℝ) ∈ K} := by
  have hc : ContinuousOn (fun x : ℝ ↦ A / x) K :=
    continuousOn_const.div continuousOn_id fun x hx ↦ (show 0 < x from hpos hx).ne'
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc
  obtain ⟨N, hN⟩ := exists_nat_gt B
  refine (Finset.range N).finite_toSet.subset ?_
  rintro j ⟨_, hj⟩
  have hjB : A / (A / (j : ℝ)) ≤ B := hB ⟨_, hj, rfl⟩
  rw [div_div_cancel₀ hA.ne'] at hjB
  apply Finset.mem_range.mpr
  exact_mod_cast hjB.trans_lt hN

/-- The gap to the next index is a lower bound for the distance to any other positive index. -/
theorem dist_div_ge {A : ℝ} (hA : 0 < A) {j l : ℕ}
    (hj : 0 < j) (hl : 0 < l) (hne : j ≠ l) :
    dist (A / (j : ℝ)) (A / (l : ℝ)) ≥ A / ((j : ℝ) * ((j : ℝ) + 1)) := by
  have forward (m n : ℕ) (hm : 0 < m) (hmn : m < n) :
      A / ((m : ℝ) * ((m : ℝ) + 1)) ≤ dist (A / (m : ℝ)) (A / (n : ℝ)) := by
    have hstep : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmn
    rw [Real.dist_eq]
    calc
      A / ((m : ℝ) * ((m : ℝ) + 1)) = A / (m : ℝ) - A / ((m : ℝ) + 1) := by
        field_simp
        ring
      _ ≤ A / (m : ℝ) - A / (n : ℝ) :=
        sub_le_sub_left (div_le_div_of_nonneg_left hA.le (by positivity) hstep) _
      _ ≤ _ := le_abs_self _
  rcases lt_or_gt_of_ne hne with h | h
  · exact forward j l hj h
  · rw [dist_comm]
    have hlj : (l : ℝ) ≤ (j : ℝ) := by exact_mod_cast h.le
    exact le_trans (div_le_div_of_nonneg_left hA.le (by positivity)
      (mul_le_mul hlj (add_le_add_left hlj 1) (by positivity) (by positivity))) (forward l j hl h)

#print axioms finite_div_mem_compact
#print axioms dist_div_ge

end Q03
end R19
end GoldbachBelowTwo.Hydra051.Independent
