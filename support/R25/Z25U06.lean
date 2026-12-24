import CuspPatch24
import Front23
import Finish22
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
namespace R25
open R24
open R23
open R22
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

namespace Lemma06

/-- Pair the integrated finite sum with X, retaining the complex coefficients b. -/
theorem conj_atom {ι : Type} [Fintype ι] {α : Type} [MeasurableSpace α]
    (μ : Measure α) (X : α → ℂ) (u : ℝ → ι → α → ℂ) (E b : ℝ → ι → ℂ)
    (ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (hi : ∀ᵐ t ∂ν, ∀ j, Integrable (fun z ↦ u t j z * conj (X z)) μ)
    (he : ∀ t j, (∫ z, u t j z * conj (X z) ∂μ) = E t j)
    (hF : Integrable (fun p : ℝ × α ↦ (∑ j, b p.1 j * u p.1 j p.2) * conj (X p.2))
      (ν.prod μ)) :
    Integrable (fun z ↦ (∫ t, ∑ j, b t j * u t j z ∂ν) * conj (X z)) μ ∧
      (∫ z, (∫ t, ∑ j, b t j * u t j z ∂ν) * conj (X z) ∂μ) =
        ∫ t, ∑ j, b t j * E t j ∂ν := by
  have hp : (fun z ↦ (∫ t, ∑ j, b t j * u t j z ∂ν) * conj (X z)) =
      (fun z ↦ ∫ t, (∑ j, b t j * u t j z) * conj (X z) ∂ν) :=
    funext fun z ↦ (integral_mul_const (conj (X z)) (fun t ↦ ∑ j, b t j * u t j z)).symm
  rw [hp]
  refine ⟨hF.integral_prod_right, ?_⟩
  calc
    _ = ∫ t, ∫ z, (∑ j, b t j * u t j z) * conj (X z) ∂μ ∂ν :=
      (integral_integral_swap (f := fun t z ↦ (∑ j, b t j * u t j z) * conj (X z)) hF).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hi] with t ht
      simp only [Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum Finset.univ (f := fun j z ↦ b t j * (u t j z * conj (X z)))
        (fun j _ ↦ (ht j).const_mul _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, he t j]

#print axioms conj_atom

end Lemma06
end R25
end GoldbachBelowTwo.Hydra051.Independent
