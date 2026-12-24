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

namespace N06
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Kuz R13.TwoCusps

/-- Normalize the signed arguments before changing the modulus index. -/
theorem normalized_side (q : ℕ) (σ : SL2R) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    kloostermanSide q 1 σ h (signed b n) f =
      ∑' γ : modulusSet q 1 σ, kloostermanSum q 1 σ h (signed b n) γ.val / (γ.val : ℂ) *
        f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / γ.val) := by
  rw [show signed b n = Review101.idx b n by cases b <;> rfl]
  unfold kloostermanSide
  refine tsum_congr fun γ ↦ ?_
  rw [Complex.ofReal_div, Complex.ofReal_one, Z216.Fold.Print.T17.idx_abs]
  ring

/-- Both charts and both signs, without any restriction on the test function. -/
theorem side (q : ℕ) [NeZero q] (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    kloostermanSide q 1 (R13.TwoCusps.chart q w) h (R10.Kuz.signed b n) f =
      R13.TwoCusps.geometric q w b h n f := by
  cases w
  · simp only [R13.TwoCusps.chart, geometric, Bool.false_eq_true, ↓reduceIte]
    rw [normalized_side, ← (E11.moduli q).tsum_eq]
    refine tsum_congr fun a ↦ ?_
    change kloostermanSum q 1 1 h (signed b n) a.val / ((a.val : ℝ) : ℂ) *
      f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / a.val) = _
    rw [kloostermanSum_one_eq a.property.1 a.property.2, Complex.ofReal_natCast]
  · simp only [R13.TwoCusps.chart, geometric, ↓reduceIte, Kuz.geo]
    rw [normalized_side, moduli_eq (fricke_shifts (NeZero.pos q)),
      ← (modEquiv (NeZero.pos q)).tsum_eq]
    refine tsum_congr fun c ↦ ?_
    change kloostermanSum q 1 (fricke q (NeZero.pos q)) h (signed b n) (c.val * Real.sqrt q) /
      ((c.val * Real.sqrt q : ℝ) : ℂ) *
      f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / (c.val * Real.sqrt q)) = _
    rw [R10.G07.fricke_term c.property.1 c.property.2]

#print axioms normalized_side
#print axioms side
end N06
end R17
end GoldbachBelowTwo.Hydra051.Independent
