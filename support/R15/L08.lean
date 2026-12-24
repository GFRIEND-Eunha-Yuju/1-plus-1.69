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
namespace R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace L08

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]

/-- Expanding the weighted Gram integrals of G in the family F gives orthogonal unit rows. -/
theorem gram (μ : Measure X) (z : X → ℝ) (F G : ι → X → ℂ) (A : Matrix ι ι ℂ)
    (hInt : ∀ i j, Integrable (fun x ↦ F i x * conj (F j x) * (z x : ℂ)) μ)
    (hF : ∀ i j, (∫ x, F i x * conj (F j x) * (z x : ℂ) ∂μ) = if i = j then 1 else 0)
    (hG : ∀ i j, (∫ x, G i x * conj (G j x) * (z x : ℂ) ∂μ) = if i = j then 1 else 0)
    (hExp : ∀ i x, G i x = ∑ k, A i k * F k x) :
    ∀ i j, ∑ k, A i k * conj (A j k) = if i = j then 1 else 0 := by
  intro i j
  let t (k l : ι) (x : X) :=
    (A i k * conj (A j l)) * (F k x * conj (F l x) * (z x : ℂ))
  have ht (k l : ι) : Integrable (t k l) μ :=
    (hInt k l).const_mul (A i k * conj (A j l))
  have expand : (fun x ↦ G i x * conj (G j x) * (z x : ℂ)) =
      fun x ↦ ∑ k, ∑ l, t k l x := by
    funext x
    rw [hExp i x, hExp j x, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul]
    unfold t
    ring
  rw [← hG i j, expand, integral_finsetSum _ (f := fun k x ↦ ∑ l, t k l x)
    (fun k _ ↦ integrable_finsetSum _ (f := t k) (fun l _ ↦ ht k l))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ (f := t k) (fun l _ ↦ ht k l)]
  simp [t, integral_const_mul, hF, mul_ite]

/-- The unweighted Gram identity is the case of constant weight one. -/
theorem bare (μ : Measure X) (F G : ι → X → ℂ) (A : Matrix ι ι ℂ)
    (hInt : ∀ i j, Integrable (fun x ↦ F i x * conj (F j x)) μ)
    (hF : ∀ i j, (∫ x, F i x * conj (F j x) ∂μ) = if i = j then 1 else 0)
    (hG : ∀ i j, (∫ x, G i x * conj (G j x) ∂μ) = if i = j then 1 else 0)
    (hExp : ∀ i x, G i x = ∑ k, A i k * F k x) :
    ∀ i j, ∑ k, A i k * conj (A j k) = if i = j then 1 else 0 := by
  refine gram μ (fun _ ↦ 1) F G A ?_ ?_ ?_ hExp
  · simpa using hInt
  · simpa using hF
  · simpa using hG

#print axioms gram
#print axioms bare

end L08
end R15
end GoldbachBelowTwo.Hydra051.Independent
