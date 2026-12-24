import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace G02
open WitnessMove Paper39 P39 B2 C18

/-- Transfer the real L² Parseval sum on the R9 test class to the complex integral identity. -/
theorem integral {q : ℕ} {F : ℕ → ℍ → ℂ}
    (hF : ∀ i, MemLp (F i) 2 (areaAt q))
    (hs : ∀ f : ℍ → ℂ, ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} →
      Invar q f → (∃ B : ℝ, ∀ z, ‖f z‖ ≤ B) → ∀ hf : MemLp f 2 (areaAt q),
      (∀ σ, IsScalingMatrix q σ → ∀ y : ℝ, ∀ hy : 0 < y,
        (∫ x in (0 : ℝ)..1, f (σ • hpt x y hy)) = 0) →
      HasSum (fun i => ‖inner ℂ ((hF i).toLp (F i)) (hf.toLp f)‖ ^ 2) (‖hf.toLp f‖ ^ 2)) :
    R9.Spatial.Parseval q F := by
  intro f smooth inv bounded hf zero
  have energy : ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) = ∫ z, f z * conj (f z) ∂areaAt q := by
    rw [Complex.ofReal_pow, ← R6.inner_area hf hf, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal]
  simpa only [R6.inner_area, energy] using
    Complex.hasSum_ofReal.mpr (hs f smooth inv bounded hf zero)

#print axioms integral
end G02
end R10
end GoldbachBelowTwo.Hydra051.Independent
