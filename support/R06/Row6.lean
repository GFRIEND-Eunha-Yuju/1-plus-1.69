import Pascadi6
import C14Cusp
import C15Cusp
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

/-- Classical pointwise data at integral cusp coordinates. The eigenvalue is
real. No global sup bound or project-specific interval integral is supplied. -/
structure ClassicalRow (q : ℕ) (a : ℝ) (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im}
  inv : Invar q f
  eigen : ∀ z : ℂ, 0 < z.im →
    laplacian (f ∘ UpperHalfPlane.ofComplex) z = a * (f ∘ UpperHalfPlane.ofComplex) z
  decay : ∀ r : SL(2,ℤ), Tendsto (fun z : ℍ => f (r • z)) UpperHalfPlane.atImInfty (𝓝 0)
  modes : ∀ γ : SL(2, ℤ), ∃ w : ℕ, 0 < w ∧ w ∣ q ∧
      ∀ y : ℝ, ∀ hy : 0 < y, ∃ c : ℤ → ℂ, c 0 = 0 ∧
        ∀ x : ℝ, HasSum (fun m : ℤ ↦ c m * eAdd ((m : ℝ) * x / w))
          (f (γ • hpt x y hy))

variable {q : ℕ} {a : ℝ} {f : ℍ → ℂ}
#check C15.cuspidal_of_hasSum
#check C14.bounded_of_cusp_decay
#print Book
#print Maa
#print Article4.Pair

theorem classical_to_maass (hq : 0 < q) (c : ClassicalRow q a f) :
    IsMaassCuspForm q (spec a) f := by
  refine ⟨c.smooth,c.inv,?_,C14.bounded_of_cusp_decay hq c.smooth c.inv c.decay,?_⟩
  · intro z hz
    rw [spec_sq]
    exact c.eigen z hz
  · exact C15.cuspidal_of_hasSum c.modes
#print axioms classical_to_maass
end R6
end GoldbachBelowTwo.Hydra051.Independent
