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

namespace Cell21

variable {C D M L R : ℝ}

/-- A common majorant for either sign of the exponent. -/
theorem seed_factor_le {x t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (hx : x ≤ t) :
    (1 + C) * (1 + Real.exp x) ≤ (1 + C) ^ 2 * (2 * Real.exp t) := by
  have hc : 1 + C ≤ (1 + C) ^ 2 := by nlinarith [sq_nonneg C]
  have he : 1 + Real.exp x ≤ 2 * Real.exp t := by
    rw [two_mul]
    exact add_le_add (Real.one_le_exp ht) (Real.exp_le_exp.mpr hx)
  exact mul_le_mul hc he (by positivity) (sq_nonneg _)

/-- A single bound accommodating a constant on either side of the sum. -/
theorem seed_sqrt_mul_le_envelope (k : ℤ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hL : L ≤ (1 + C) * (1 + Real.exp (k : ℝ)) * M ^ 2)
    (hR : R ≤ (1 + D) * (1 + Real.exp (-(k : ℝ)))) :
    Real.sqrt L * Real.sqrt R ≤ (2 * (1 + C) * (1 + D)) * Real.exp |(k : ℝ)| * M := by
  have hl := hL.trans (mul_le_mul_of_nonneg_right
    (seed_factor_le hC (abs_nonneg _) (le_abs_self (k : ℝ))) (sq_nonneg M))
  have hr := hR.trans (seed_factor_le hD (abs_nonneg _) (neg_le_abs (k : ℝ)))
  rw [← Real.sqrt_mul hL0]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    L * R ≤ ((1 + C) ^ 2 * (2 * Real.exp |(k : ℝ)|) * M ^ 2) *
        ((1 + D) ^ 2 * (2 * Real.exp |(k : ℝ)|)) :=
      mul_le_mul hl hr hR0 (hL0.trans hl)
    _ = ((2 * (1 + C) * (1 + D)) * Real.exp |(k : ℝ)| * M) ^ 2 := by ring

/-- Apply the two scalar upper bounds for the squared norms. -/
theorem seed_sqrt_mul_le_of_le (k : ℤ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hL : L ≤ C * (1 + Real.exp (k : ℝ)) * M ^ 2)
    (hR : R ≤ D * (1 + Real.exp (-(k : ℝ)))) :
    Real.sqrt L * Real.sqrt R ≤ (2 * (1 + C) * (1 + D)) * Real.exp |(k : ℝ)| * M := by
  apply seed_sqrt_mul_le_envelope k hC hD hM hL0 hR0
  · exact hL.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
      (sq_nonneg M))
  · exact hR.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (by positivity))

/-- The product of the two explicit square roots. -/
theorem seed_sqrt_mul_le (k : ℤ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M) :
    Real.sqrt (C * (1 + Real.exp (k : ℝ)) * M ^ 2) *
        Real.sqrt (D * (1 + Real.exp (-(k : ℝ)))) ≤
      (2 * (1 + C) * (1 + D)) * Real.exp |(k : ℝ)| * M :=
  seed_sqrt_mul_le_of_le k hC hD hM (by positivity) (by positivity) le_rfl le_rfl

/-- The same estimates with the constants following the parentheses. -/
theorem seed_sqrt_mul_le_of_le_right (k : ℤ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hL : L ≤ (1 + Real.exp (k : ℝ)) * C * M ^ 2)
    (hR : R ≤ (1 + Real.exp (-(k : ℝ))) * D) :
    Real.sqrt L * Real.sqrt R ≤ (2 * (1 + C) * (1 + D)) * Real.exp |(k : ℝ)| * M := by
  rw [mul_comm _ C] at hL
  rw [mul_comm _ D] at hR
  exact seed_sqrt_mul_le_of_le k hC hD hM hL0 hR0 hL hR

theorem seed_sqrt_mul_le_right (k : ℤ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M) :
    Real.sqrt ((1 + Real.exp (k : ℝ)) * C * M ^ 2) *
        Real.sqrt ((1 + Real.exp (-(k : ℝ))) * D) ≤
      (2 * (1 + C) * (1 + D)) * Real.exp |(k : ℝ)| * M :=
  seed_sqrt_mul_le_of_le_right k hC hD hM (by positivity) (by positivity) le_rfl le_rfl

/-- Constants multiplying just the exponentials inside the sums. -/
theorem seed_sqrt_mul_le_of_le_inside (k : ℤ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hL : L ≤ (1 + Real.exp (k : ℝ) * C) * M ^ 2)
    (hR : R ≤ 1 + Real.exp (-(k : ℝ)) * D) :
    Real.sqrt L * Real.sqrt R ≤ (2 * (1 + C) * (1 + D)) * Real.exp |(k : ℝ)| * M := by
  apply seed_sqrt_mul_le_envelope k hC hD hM hL0 hR0
  · refine hL.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg M))
    nlinarith [Real.exp_pos (k : ℝ)]
  · exact hR.trans (by nlinarith [Real.exp_pos (-(k : ℝ))])

theorem seed_sqrt_mul_le_inside (k : ℤ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M) :
    Real.sqrt ((1 + Real.exp (k : ℝ) * C) * M ^ 2) *
        Real.sqrt (1 + Real.exp (-(k : ℝ)) * D) ≤
      (2 * (1 + C) * (1 + D)) * Real.exp |(k : ℝ)| * M :=
  seed_sqrt_mul_le_of_le_inside k hC hD hM (by positivity) (by positivity) le_rfl le_rfl

#print axioms seed_factor_le
#print axioms seed_sqrt_mul_le_envelope
#print axioms seed_sqrt_mul_le_of_le
#print axioms seed_sqrt_mul_le
#print axioms seed_sqrt_mul_le_of_le_right
#print axioms seed_sqrt_mul_le_right
#print axioms seed_sqrt_mul_le_of_le_inside
#print axioms seed_sqrt_mul_le_inside

end Cell21
end R21
end GoldbachBelowTwo.Hydra051.Independent
