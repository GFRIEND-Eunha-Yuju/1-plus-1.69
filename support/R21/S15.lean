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
namespace R21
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

namespace Cell15

def S (i : ℤ × ℤ) : ℝ :=
  Real.exp (-|(i.1 : ℝ)|) / (1 + (i.2 : ℝ) ^ 2)

theorem summable_S : Summable S := by
  have h₁ : Summable (fun m : ℤ => Real.exp (-|(m : ℝ)|)) := by
    apply Summable.of_nat_of_neg
    all_goals
      simpa only [Int.cast_neg, abs_neg, Int.cast_natCast,
        fun n : ℕ => abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        using Real.summable_exp_neg_nat
  have h₂ : Summable (fun n : ℤ => 1 / (1 + (n : ℝ) ^ 2)) := by
    refine (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2 : ℕ))).of_norm_bounded_eventually ?_
    filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (1 + (n : ℝ) ^ 2))]
    exact one_div_le_one_div_of_le (sq_pos_of_ne_zero hn') (le_add_of_nonneg_left zero_le_one)
  unfold S
  simpa only [mul_one_div] using
    h₁.mul_of_nonneg h₂ (fun m => Real.exp_nonneg _) (fun n => by
      change 0 ≤ 1 / (1 + (n : ℝ) ^ 2)
      positivity)

private theorem summable_power (C : ℝ) (k : ℕ) (hk : k ≠ 0) :
    Summable (fun i : ℤ × ℤ =>
      C * (Real.exp (-|(i.1 : ℝ)|)) ^ k / (1 + (i.2 : ℝ) ^ 2)) := by
  have h : Summable (fun i : ℤ × ℤ =>
      (Real.exp (-|(i.1 : ℝ)|)) ^ k / (1 + (i.2 : ℝ) ^ 2)) := by
    refine summable_S.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    exact div_le_div_of_nonneg_right
      (pow_le_of_le_one (Real.exp_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))) hk) (by positivity)
  simpa only [← mul_div_assoc] using h.mul_left C

theorem summable_weighted_cube (C : ℝ) :
    Summable (fun i : ℤ × ℤ => Real.exp |(i.1 : ℝ)| *
      (C * (Real.exp (-|(i.1 : ℝ)|)) ^ 3 / (1 + (i.2 : ℝ) ^ 2))) := by
  refine (summable_power C 2 (by decide)).congr fun i => ?_
  have h : Real.exp |(i.1 : ℝ)| * Real.exp (-|(i.1 : ℝ)|) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← mul_div_assoc, mul_left_comm, pow_succ _ 2, mul_left_comm (Real.exp _), h, mul_one]

theorem summable_cube (C : ℝ) :
    Summable (fun i : ℤ × ℤ =>
      C * (Real.exp (-|(i.1 : ℝ)|)) ^ 3 / (1 + (i.2 : ℝ) ^ 2)) :=
  summable_power C 3 (by decide)

#print axioms summable_S
#print axioms summable_power
#print axioms summable_weighted_cube
#print axioms summable_cube

end Cell15
end R21
end GoldbachBelowTwo.Hydra051.Independent
