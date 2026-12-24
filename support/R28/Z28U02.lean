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
namespace R28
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
namespace Lemma02

/-- A lower bound on the second derivative controls the excess over the endpoint bound. -/
theorem convex_bound {K K1 K2 : ℝ → ℝ} {a x b C D : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) (ha : x - 2 ≤ a) (hb : b ≤ x + 2)
    (hK : ∀ y ∈ Icc a b, HasDerivAt K (K1 y) y)
    (hK1 : ∀ y ∈ Icc a b, HasDerivAt K1 (K2 y) y)
    (hK2 : ∀ y ∈ Icc a b, -C ≤ K2 y)
    (hC : 0 ≤ C) (hKa : K a ≤ D) (hKb : K b ≤ D) :
    K x ≤ D + 2 * C := by
  let F := fun y : ℝ ↦ K y + C / 2 * (y - x) ^ 2
  let F1 := fun y : ℝ ↦ K1 y + C * (y - x)
  have hF : ∀ y ∈ Icc a b, HasDerivAt F (F1 y) y := by
    intro y hy
    have hq : HasDerivAt (fun t : ℝ ↦ C / 2 * (t - x) ^ 2) (C * (y - x)) y := by
      convert (((hasDerivAt_id' y).sub_const x).fun_pow 2).const_mul (C / 2) using 1
      norm_num
      ring
    exact (hK y hy).add hq
  have hF1 : ∀ y ∈ Icc a b, HasDerivAt F1 (K2 y + C) y := by
    intro y hy
    have hq := ((hasDerivAt_id' y).sub_const x).const_mul C
    rw [mul_one] at hq
    exact (hK1 y hy).add hq
  have hconv : ConvexOn ℝ (Icc a b) F := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := F1) (f'' := fun y ↦ K2 y + C)
      (convex_Icc a b) (fun y hy ↦ (hF y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hF y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy ↦ (hF1 y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    linarith only [hK2 y (interior_subset hy)]
  have hend : ∀ y ∈ Icc a b, K y ≤ D → F y ≤ D + 2 * C := by
    intro y hy hKy
    have hs : (y - x) ^ 2 ≤ (2 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith only [ha, hy.1]) (by linarith only [hb, hy.2])
    unfold F
    linarith only [hKy, mul_le_mul_of_nonneg_left hs hC]
  have hab := hax.trans hxb
  have ha' : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb' : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hx : x ∈ segment ℝ a b := by
    rw [segment_eq_Icc hab]
    exact ⟨hax, hxb⟩
  have h := (hconv.le_on_segment ha' hb' hx).trans (max_le (hend a ha' hKa) (hend b hb' hKb))
  simpa [F] using h

#print axioms convex_bound

end Lemma02
end R28
end GoldbachBelowTwo.Hydra051.Independent
