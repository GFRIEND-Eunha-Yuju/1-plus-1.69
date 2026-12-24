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
namespace R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace L15
open Paper39 WitnessMove P39

-- The two right-hand sides in R9.Original.Point use this same B3.majorant.
#check R9.Original.Point

/-- The second summand of the point majorant absorbs a weighted bound after clearing q. -/
private theorem weighted_le_majorant {q n T : ℕ} {ε A : ℝ} (hq : 0 < q)
    (h : A * q ≤ Real.sqrt (q.gcd n) * Real.sqrt n) :
    ((q : ℝ) * T * n) ^ ε * A ≤ B3.majorant q n T ε := by
  unfold B3.majorant
  refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
  apply (le_div_iff₀ (show (0 : ℝ) < q by exact_mod_cast hq)).2
  rw [mul_right_comm (q : ℝ) (T : ℝ) (n : ℝ), mul_assoc _ A _,
    mul_assoc _ (Real.sqrt (q.gcd n)) _]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The BHM Maaß weight fits the point majorant in the 9/32 range. -/
theorem maass_le_majorant {q n T : ℕ} (hq : 0 < q) (hn : 0 < n) (_hT : 0 < T)
    {ε : ℝ} (_hε : 0 < ε)
    (h : (T : ℝ) ^ 2 * q ≤ Real.sqrt (q.gcd n) * (n : ℝ) ^ (9 / 32 : ℝ)) :
    ((q : ℝ) * T * n) ^ ε * (T : ℝ) ^ 2 * (n : ℝ) ^ (2 * (7 / 64) : ℝ) ≤
      B3.majorant q n T ε := by
  rw [mul_assoc _ ((T : ℝ) ^ 2) _]
  refine weighted_le_majorant hq ?_
  rw [mul_right_comm ((T : ℝ) ^ 2) _ (q : ℝ)]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : 0 ≤ (n : ℝ) ^ (2 * (7 / 64) : ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_right h hw).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hn', show (9 / 32 : ℝ) + 2 * (7 / 64) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow]

/-- The holomorphic BHM weight fits throughout the square-root range. -/
theorem hol_le_majorant {q n T : ℕ} (hq : 0 < q) (_hn : 0 < n) (_hT : 0 < T)
    {ε : ℝ} (_hε : 0 < ε)
    (h : (T : ℝ) ^ 2 * q ≤ Real.sqrt (q.gcd n) * Real.sqrt n) :
    ((q : ℝ) * T * n) ^ ε * (T : ℝ) ^ 2 ≤ B3.majorant q n T ε :=
  weighted_le_majorant hq h

/-- Every natural window in the Maaß range also lies in the holomorphic range. -/
theorem maass_range_implies_hol_range {q n T : ℕ} (hn : 0 < n)
    (h : (T : ℝ) ^ 2 * q ≤ Real.sqrt (q.gcd n) * (n : ℝ) ^ (9 / 32 : ℝ)) :
    (T : ℝ) ^ 2 * q ≤ Real.sqrt (q.gcd n) * Real.sqrt n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)

#print axioms maass_le_majorant
#print axioms hol_le_majorant
#print axioms maass_range_implies_hol_range
end L15
end R15
end GoldbachBelowTwo.Hydra051.Independent
