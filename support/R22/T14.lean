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
namespace R22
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

namespace Piece14

/-- The real angles agree exactly, before taking the complex exponential. -/
theorem phase_split_real {y : ℝ} (hy : 0 < y) (n : ℕ) {s X : ℝ} (A D Y : ℝ)
    (hs : s = (X + D) / y) :
    2 * Real.pi * (A - s * Y) + 2 * Real.pi * ((n : ℝ) * X) =
      2 * Real.pi * (A - (n : ℝ) * D) +
        (2 * Real.pi * (n : ℝ) * y - 2 * Real.pi * Y) * s := by
  have hX : X = s * y - D := by linarith only [(eq_div_iff hy.ne').mp hs]
  rw [hX]
  ring

/-- Separate the constant additive character from the variable orbital phase. -/
theorem phase_split {y : ℝ} (hy : 0 < y) (n : ℕ) {s X : ℝ} (A D Y : ℝ)
    (hs : s = (X + D) / y) :
    eAdd (A - s * Y) * eAdd ((n : ℝ) * X) =
      eAdd (A - (n : ℝ) * D) *
        R19.Heights19.phase (2 * Real.pi * Y) (2 * Real.pi * (n : ℝ) * y) s := by
  have he (x : ℝ) : eAdd x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    unfold eAdd
    apply congrArg Complex.exp
    push_cast
    ring
  rw [he, he, he, R19.Heights19.phase, ← Complex.exp_add, ← Complex.exp_add,
    ← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add,
    phase_split_real hy n A D Y hs]

/-- The rescaled height is the lower argument of the orbital kernel. -/
theorem height_lower {c y s Y : ℝ} {n : ℕ} (hc : 0 < c) (hy : 0 < y) (hn : 0 < n)
    (hY : Y = 1 / (c ^ 2 * y * (1 + s ^ 2))) :
    2 * Real.pi * Y =
      R19.Jacobian19.lower ((4 * Real.pi * Real.sqrt (n : ℝ) / c) / Real.sqrt (1 + s ^ 2))
        (2 * Real.pi * (n : ℝ) * y) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : 0 < 1 + s ^ 2 := by positivity
  rw [hY, R19.Jacobian19.lower, div_pow, div_pow, mul_pow (4 * Real.pi),
    Real.sq_sqrt hn'.le, Real.sq_sqrt hr.le]
  field_simp
  ring

/-- The two square-root weights combine without a sign ambiguity since c is positive. -/
theorem sqrt_weight {c y s Y : ℝ} (hc : 0 < c) (hy : 0 < y)
    (hY : Y = 1 / (c ^ 2 * y * (1 + s ^ 2))) :
    Real.sqrt Y * Real.sqrt y = 1 / (c * Real.sqrt (1 + s ^ 2)) := by
  have hnonneg : 0 ≤ Y := by rw [hY]; positivity
  have hprod : Y * y = 1 / (c ^ 2 * (1 + s ^ 2)) := by
    rw [hY]
    field_simp
  rw [← Real.sqrt_mul hnonneg, hprod, Real.sqrt_div (by norm_num), Real.sqrt_one,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

#print axioms phase_split_real
#print axioms phase_split
#print axioms height_lower
#print axioms sqrt_weight

end Piece14
end R22
end GoldbachBelowTwo.Hydra051.Independent
