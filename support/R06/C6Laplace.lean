import OnlyValue
import C6Chain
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
namespace R6

namespace C6

/-- The weight-zero Laplacian in V7Port, with real gradient and trace sums.
No chart or positivity assumption is needed for the identity of total functions. -/
theorem laplacian_comp {A : ℂ → ℝ} {φ : ℝ → ℂ} {z : ℂ}
    (hA : ContDiffAt ℝ ∞ A z) (hφ : ContDiff ℝ ∞ φ) :
    GoldbachBelowTwo.V7Port.Spectral.laplacian (φ ∘ A) z =
      -(z.im : ℂ) ^ 2 *
        (deriv (deriv φ) (A z) *
          (((fderiv ℝ A z 1) ^ 2 + (fderiv ℝ A z Complex.I) ^ 2 : ℝ) : ℂ) +
         deriv φ (A z) *
          ((iteratedFDeriv ℝ 2 A z ![1, 1] +
             iteratedFDeriv ℝ 2 A z ![Complex.I, Complex.I] : ℝ) : ℂ)) := by
  unfold GoldbachBelowTwo.V7Port.Spectral.laplacian
  rw [chain_diag hA hφ 1, chain_diag hA hφ Complex.I]
  simp only [Complex.ofReal_add, Complex.ofReal_pow]
  ring

end C6
end R6
end GoldbachBelowTwo.Hydra051.Independent
