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

namespace Cell16

/-- A uniform sixth-power lower bound for the rescaled exponential gap. -/
theorem exists_uniform_exp_gap_lower_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℤ) (u z : ℝ),
      a / Real.exp ((k : ℝ) + 1) ≤ u →
      u ≤ b / Real.exp ((k : ℝ) - 1) →
      |z| ≤ 1 / 2 →
      c ≤ Real.exp (-|(k : ℝ)|) ^ 6 *
        (1 + |(Real.exp ((k : ℝ) + 4 * z) - u) / (2 * Real.pi)| ^ 6) := by
  let m := min (Real.exp (-2)) (a / Real.exp 1)
  let B := max (b / Real.exp (-1)) (Real.exp 2)
  let C := 2 * Real.pi + B
  have hm : 0 < m := lt_min (Real.exp_pos _) (div_pos ha (Real.exp_pos _))
  have hB : 0 < B := lt_of_lt_of_le (Real.exp_pos 2) (le_max_right _ _)
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hC : 0 < C := add_pos hp hB
  refine ⟨(m / C) ^ 6, pow_pos (div_pos hm hC) _, ?_⟩
  intro k u z hu₁ hu₂ hz
  let w := Real.exp ((k : ℝ) + 4 * z)
  let y := Real.exp (-|(k : ℝ)|)
  let d := (w - u) / (2 * Real.pi)
  let t := max 1 |d|
  have hy : 0 < y := Real.exp_pos _
  -- On each half-line one term is bounded by B and the other is at least m / y.
  have hgap : m ≤ y * (|w - u| + B) := by
    rcases le_total 0 (k : ℝ) with hk | hk
    · have hu : u ≤ B := by
        refine hu₂.trans (le_trans ?_ (le_max_left _ _))
        exact div_le_div_of_nonneg_left (ha.le.trans hab) (Real.exp_pos _)
          (Real.exp_monotone (by linarith only [hk]))
      calc
        m ≤ Real.exp (-2) := min_le_left _ _
        _ ≤ y * w := by
          dsimp only [y, w]
          rw [abs_of_nonneg hk, ← Real.exp_add]
          exact Real.exp_monotone (by linarith only [(abs_le.mp hz).1])
        _ ≤ y * (|w - u| + B) := mul_le_mul_of_nonneg_left
          (by linarith only [le_abs_self (w - u), hu]) hy.le
    · have hw : w ≤ B := by
        refine le_trans ?_ (le_max_right _ _)
        exact Real.exp_monotone (by linarith only [hk, (abs_le.mp hz).2])
      calc
        m ≤ a / Real.exp 1 := min_le_right _ _
        _ = y * (a / Real.exp ((k : ℝ) + 1)) := by
          dsimp only [y]
          rw [abs_of_nonpos hk, neg_neg, Real.exp_add, ← mul_div_assoc,
            mul_div_mul_left _ _ (Real.exp_pos _).ne']
        _ ≤ y * u := mul_le_mul_of_nonneg_left hu₁ hy.le
        _ ≤ y * (|w - u| + B) := mul_le_mul_of_nonneg_left
          (by linarith only [neg_le_abs (w - u), hw]) hy.le
  have hd : |w - u| = 2 * Real.pi * |d| := by
    dsimp only [d]
    rw [abs_div, abs_of_pos hp, mul_div_cancel₀ _ hp.ne']
  have hlinear : m / C ≤ y * t := by
    apply (div_le_iff₀ hC).mpr
    calc
      m ≤ y * (|w - u| + B) := hgap
      _ ≤ y * (2 * Real.pi * t + B * t) := by
        rw [hd]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hp.le)
            (le_mul_of_one_le_right hB.le (le_max_left _ _))) hy.le
      _ = y * t * C := by dsimp only [C]; ring
  have ht : t ^ 6 ≤ 1 + |d| ^ 6 := by
    dsimp only [t]
    rcases le_total |d| 1 with h | h
    · rw [max_eq_left h, one_pow]
      exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left zero_le_one
  calc
    (m / C) ^ 6 ≤ (y * t) ^ 6 := pow_le_pow_left₀ (div_pos hm hC).le hlinear _
    _ = y ^ 6 * t ^ 6 := mul_pow _ _ _
    _ ≤ y ^ 6 * (1 + |d| ^ 6) := mul_le_mul_of_nonneg_left ht (pow_nonneg hy.le _)

#print axioms exists_uniform_exp_gap_lower_bound

end Cell16
end R21
end GoldbachBelowTwo.Hydra051.Independent
