import Wave9
import Finish8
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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace F18

/-- On a positive horizontal line the complex extension evaluates at the actual point. -/
theorem atXY_hpt (g : ℍ → ℂ) (x y : ℝ) (hy : 0 < y) :
    atXY (g ∘ UpperHalfPlane.ofComplex) x y = g (hpt x y hy) :=
  congrArg g (UpperHalfPlane.ofComplex_apply (hpt x y hy))

/-- Invariance gives unit period in every normalized chart. -/
theorem periodic (f : ℍ → ℂ) (q : ℕ) [NeZero q] (hf : R6.Invar q f) (i : IndexB q) :
    ∀ x y : ℝ, 0 < y →
      atXY ((fun w : ℍ => f (chart i • w)) ∘ UpperHalfPlane.ofComplex) (x + 1) y =
      atXY ((fun w : ℍ => f (chart i • w)) ∘ UpperHalfPlane.ofComplex) x y := by
  intro x y hy
  have hs : Review205.shift 1 • hpt x y hy = hpt (x + 1) y hy :=
    Review208.line_shift hy x 1
  rw [atXY_hpt _ _ _ hy, atXY_hpt _ _ _ hy, ← hs]
  exact R7.shifted _ (chart_ok i).1 hf _

/-- Convert the classical zero constant term for this chart to the field of ModeData. -/
theorem mean (f : ℍ → ℂ) {q : ℕ} [NeZero q] (i : IndexB q)
    (hzero : ∀ y : ℝ, ∀ hy : 0 < y, (∫ x in (0 : ℝ)..1, f (chart i • hpt x y hy)) = 0) :
    ∀ y : ℝ, 0 < y → (∫ x in (0 : ℝ)..1,
      atXY ((fun w : ℍ => f (chart i • w)) ∘ UpperHalfPlane.ofComplex) x y) = 0 := by
  intro y hy
  simp only [fun x => atXY_hpt (fun w => f (chart i • w)) x y hy]
  exact hzero y hy

/-- The integral-chart condition in TestCusp already gives this normalized mean. -/
theorem mean_of_testCusp {f : ℍ → ℂ} {q : ℕ} [NeZero q] (hf : R7.TestCusp q f)
    (i : IndexB q) :
    ∀ y : ℝ, 0 < y → (∫ x in (0 : ℝ)..1,
      atXY ((fun w : ℍ => f (chart i • w)) ∘ UpperHalfPlane.ofComplex) x y) = 0 :=
  mean f i (hf.norm_zero (chart i) (chart_ok i).1)

#check @periodic
#check @mean
#check @mean_of_testCusp
#print axioms atXY_hpt
#print axioms periodic
#print axioms mean
#print axioms mean_of_testCusp

end F18
end R9
end GoldbachBelowTwo.Hydra051.Independent
