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

namespace L17

/-- Bound both terms of the pointwise majorant by the same quantity. -/
private theorem majorant_le_mul {ε a : ℝ} {q n T : ℕ}
    (hε : 0 < ε) (hq : 0 < q) (hn : 0 < n) (hT : 0 < T) (ha : 1 ≤ a)
    (h : Real.sqrt (q.gcd n) * Real.sqrt n ≤ (q : ℝ) * (T : ℝ)^2 * a) :
    B3.majorant q n T ε ≤ 2 * ((q : ℝ) * T * n)^ε * (T : ℝ)^2 * a := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  let A := ((q : ℝ) * T * n)^ε
  have hA : 1 ≤ A :=
    Real.one_le_rpow (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hq1 hT1) hn1) hε.le
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hmain : (T : ℝ)^2 ≤ A * (T : ℝ)^2 * a :=
    (le_mul_of_one_le_left (sq_nonneg (T : ℝ)) hA).trans
      (le_mul_of_one_le_right (mul_nonneg hA0 (sq_nonneg _)) ha)
  have herr : A * Real.sqrt (q.gcd n) * Real.sqrt n / q ≤ A * (T : ℝ)^2 * a := by
    apply (div_le_iff₀ (show 0 < (q : ℝ) by positivity)).2
    rw [mul_assoc A]
    exact (mul_le_mul_of_nonneg_left h hA0).trans_eq (by ring)
  unfold B3.majorant
  rw [mul_right_comm (q : ℝ) (n : ℝ) (T : ℝ)]
  exact (add_le_add hmain herr).trans_eq (by dsimp [A]; ring)

/-- The Maaß estimate on the complementary range with exponent 9/32. -/
theorem majorant_le_maass {ε : ℝ} {q n T : ℕ}
    (hε : 0 < ε) (hq : 0 < q) (hn : 0 < n) (hT : 0 < T)
    (h : Real.sqrt (q.gcd n) * (n : ℝ)^(9/32 : ℝ) ≤ (q : ℝ) * (T : ℝ)^2) :
    B3.majorant q n T ε ≤
      2 * ((q : ℝ) * T * n)^ε * (T : ℝ)^2 * (n : ℝ)^(2 * (7/64) : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine majorant_le_mul hε hq hn hT (Real.one_le_rpow hn1 (by norm_num)) ?_
  have hs : Real.sqrt n = (n : ℝ)^(9/32 : ℝ) * (n : ℝ)^(2 * (7/64) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (zero_lt_one.trans_le hn1)]
    norm_num
  rw [hs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- The holomorphic estimate on the complementary square-root range. -/
theorem majorant_le_hol {ε : ℝ} {q n T : ℕ}
    (hε : 0 < ε) (hq : 0 < q) (hn : 0 < n) (hT : 0 < T)
    (h : Real.sqrt (q.gcd n) * Real.sqrt n ≤ (q : ℝ) * (T : ℝ)^2) :
    B3.majorant q n T ε ≤ 2 * ((q : ℝ) * T * n)^ε * (T : ℝ)^2 := by
  simpa only [mul_one] using
    (majorant_le_mul hε hq hn hT (le_refl (1 : ℝ)) (by simpa only [mul_one] using h))

#print axioms majorant_le_maass
#print axioms majorant_le_hol

end L17
end R15
end GoldbachBelowTwo.Hydra051.Independent
