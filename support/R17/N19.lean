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
namespace R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace N19
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Kuz

variable {q : ℕ} [NeZero q] (C : Spatial.CuspBasis q)

/-- The discrete analogue of R16.Pairing uses the existing K-expansion
coefficients from Spatial.Roster.series at both cusps. -/
def discreteK (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) : ℂ :=
  ∑' i : ℕ,
    (conj (C.rows.coeff 1 i h) * C.rows.coeff (TwoCusps.chart q w) i (Kuz.signed b n) / 4) /
      Complex.cosh (Real.pi * spec (C.ev i)) * Kuz.transform b f (spec (C.ev i))

variable {h n : ℕ}

/-- Each column already includes its own factor of twice the square root. -/
theorem scales (w b : Bool) (hh : 0 < h) (hn : 0 < n) (i : ℕ) :
    C.rows.coeff 1 i h = Fiber.rho C 1 i h * (2 * (Real.sqrt h : ℂ)) ∧
    C.rows.coeff (TwoCusps.chart q w) i (Kuz.signed b n) =
      Fiber.rho C (TwoCusps.chart q w) i (Kuz.signed b n) * (2 * (Real.sqrt n : ℂ)) := by
  have hs : IsScalingMatrix q (TwoCusps.chart q w) := by
    cases w
    · exact (charts (NeZero.pos q)).1
    · exact B7.scalingW (NeZero.pos q)
  have nz : Kuz.signed b n ≠ 0 := by cases b <;> simp [Kuz.signed, hn.ne']
  have x := Fiber.read C 1 (charts (NeZero.pos q)).1 i (Int.natCast_ne_zero.mpr hh.ne')
  have y := Fiber.read C _ hs i nz
  simp only [Spatial.Roster.coeff, Spatial.priceCoeff, x, y, Int.natAbs_natCast,
    H17.abs_signed, and_self]

theorem product_div_four (w b : Bool) (hh : 0 < h) (hn : 0 < n) (i : ℕ) :
    conj (C.rows.coeff 1 i h) * C.rows.coeff (TwoCusps.chart q w) i (Kuz.signed b n) / 4 =
      (Real.sqrt ((h : ℝ) * n) : ℂ) *
        (conj (Fiber.rho C 1 i h) * Fiber.rho C (TwoCusps.chart q w) i (Kuz.signed b n)) := by
  obtain ⟨x, y⟩ := scales C w b hh hn i
  rw [x, y]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Real.sqrt_mul (Nat.cast_nonneg h),
    Complex.ofReal_mul]
  ring

/-- The two K factors absorb the entire outer square root in the W formula. -/
theorem discreteK_eq (w b : Bool) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    discreteK C w b h n f = TwoCusps.discrete C w b h n f := by
  rw [discreteK, TwoCusps.discrete, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [product_div_four C w b hh hn i, mul_div_assoc, mul_assoc]

#print axioms scales
#print axioms product_div_four
#print axioms discreteK_eq

end N19
end R17
end GoldbachBelowTwo.Hydra051.Independent
