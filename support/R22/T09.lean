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

namespace Piece09

variable {α ι : Type*} [MeasurableSpace α] {τ : ℤ → α ≃ᵐ α} {E : Set α}
  {f : α → ℂ} {μ : Measure α}

section Trace

variable (huniq : ∀ x, ∃! j, τ j x ∈ E) (hinv : ∀ j x, f (τ j x) = f x)
include huniq hinv

/-- A zero-preserving observable of the trace has just one possible nonzero term. -/
theorem hasSum_trace_apply {B : Type*} [NormedAddCommGroup B]
    (g : ℂ → B) (hg : g 0 = 0) (x : α) :
    HasSum (fun j ↦ g (E.indicator f (τ j x))) (g (f x)) := by
  obtain ⟨j, hj, hu⟩ := huniq x
  have hs : HasSum (fun k ↦ g (E.indicator f (τ k x))) (g (E.indicator f (τ j x))) := by
    apply hasSum_single j
    intro k hk
    rw [Set.indicator_of_notMem (fun h ↦ hk (hu k h)), hg]
  rwa [Set.indicator_of_mem hj, hinv] at hs

theorem hasSum_trace (x : α) :
    HasSum (fun j ↦ E.indicator f (τ j x)) (f x) :=
  hasSum_trace_apply huniq hinv id rfl x

theorem hasSum_trace_norm (x : α) :
    HasSum (fun j ↦ ‖E.indicator f (τ j x)‖) ‖f x‖ :=
  hasSum_trace_apply huniq hinv (fun z ↦ ‖z‖) norm_zero x

theorem tsum_trace (x : α) : (∑' j, E.indicator f (τ j x)) = f x :=
  (hasSum_trace huniq hinv x).tsum_eq

theorem tsum_trace_norm (x : α) : (∑' j, ‖E.indicator f (τ j x)‖) = ‖f x‖ :=
  (hasSum_trace_norm huniq hinv x).tsum_eq

/-- This equivalence also works for uncountable families of sample points. -/
theorem summable_prod_trace_norm_iff (v : ι → α) :
    Summable (fun p : ι × ℤ ↦ ‖E.indicator f (τ p.2 (v p.1))‖) ↔
      Summable (fun i ↦ ‖f (v i)‖) := by
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  simp only [tsum_trace_norm huniq hinv]
  exact and_iff_right (fun i ↦ (hasSum_trace_norm huniq hinv (v i)).summable)

/-- Absolute convergence and both totals, with no measure or integrability assumption. -/
theorem prod_trace (v : ι → α) (hv : Summable (fun i ↦ ‖f (v i)‖)) :
    Summable (fun p : ι × ℤ ↦ ‖E.indicator f (τ p.2 (v p.1))‖) ∧
    Summable (fun p : ι × ℤ ↦ E.indicator f (τ p.2 (v p.1))) ∧
    (∑' p : ι × ℤ, E.indicator f (τ p.2 (v p.1))) = ∑' i, f (v i) ∧
    (∑' p : ι × ℤ, ‖E.indicator f (τ p.2 (v p.1))‖) = ∑' i, ‖f (v i)‖ := by
  have hn := (summable_prod_trace_norm_iff huniq hinv v).2 hv
  have hc : Summable (fun p : ι × ℤ ↦ E.indicator f (τ p.2 (v p.1))) := hn.of_norm
  refine ⟨hn, hc, hc.tsum_prod.trans ?_, hn.tsum_prod.trans ?_⟩
  · exact tsum_congr (fun i ↦ tsum_trace huniq hinv (v i))
  · exact tsum_congr (fun i ↦ tsum_trace_norm huniq hinv (v i))

theorem integral_tsum_trace (μ : Measure α) :
    (∫ x, ∑' j, E.indicator f (τ j x) ∂μ) = ∫ x, f x ∂μ := by
  simp only [tsum_trace huniq hinv]

theorem integral_tsum_trace_norm (μ : Measure α) :
    (∫ x, ∑' j, ‖E.indicator f (τ j x)‖ ∂μ) = ∫ x, ‖f x‖ ∂μ := by
  simp only [tsum_trace_norm huniq hinv]

end Trace

/-- Changing variables uses the pushforward measure, with no preservation hypothesis. -/
theorem integral_trace_map (hE : MeasurableSet E) (μ : Measure α)
    (τ : ℤ → α ≃ᵐ α) (f : α → ℂ) (j : ℤ) :
    (∫ x, E.indicator f (τ j x) ∂μ) = ∫ y in E, f y ∂μ.map (τ j) := by
  rw [← integral_map_equiv (τ j) (E.indicator f), integral_indicator hE]

theorem trace_preimage_apply (hinv : ∀ j x, f (τ j x) = f x) {B : Type*} [Zero B]
    (g : ℂ → B) (hg : g 0 = 0) (E : Set α) (j : ℤ) :
    (fun x ↦ g (E.indicator f (τ j x))) = (τ j ⁻¹' E).indicator (fun x ↦ g (f x)) := by
  funext x
  by_cases h : τ j x ∈ E
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show x ∈ τ j ⁻¹' E from h), hinv]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show x ∉ τ j ⁻¹' E from h), hg]

theorem integral_trace_preimage (hE : MeasurableSet E) (hinv : ∀ j x, f (τ j x) = f x)
    (μ : Measure α) (j : ℤ) :
    (∫ x, E.indicator f (τ j x) ∂μ) = ∫ x in τ j ⁻¹' E, f x ∂μ := by
  have heq : (fun x ↦ E.indicator f (τ j x)) = (τ j ⁻¹' E).indicator f :=
    trace_preimage_apply hinv id rfl E j
  rw [heq, integral_indicator (hE.preimage (τ j).measurable)]

theorem integral_trace_norm_map (hE : MeasurableSet E) (μ : Measure α)
    (τ : ℤ → α ≃ᵐ α) (f : α → ℂ) (j : ℤ) :
    (∫ x, ‖E.indicator f (τ j x)‖ ∂μ) = ∫ y in E, ‖f y‖ ∂μ.map (τ j) := by
  have heq : (fun x ↦ ‖E.indicator f x‖) = E.indicator (fun x ↦ ‖f x‖) := by
    funext x
    by_cases hx : x ∈ E <;> simp [hx]
  rw [← integral_map_equiv (τ j) (fun y ↦ ‖E.indicator f y‖), heq, integral_indicator hE]

theorem integral_trace_norm_preimage (hE : MeasurableSet E) (hinv : ∀ j x, f (τ j x) = f x)
    (μ : Measure α) (j : ℤ) :
    (∫ x, ‖E.indicator f (τ j x)‖ ∂μ) = ∫ x in τ j ⁻¹' E, ‖f x‖ ∂μ := by
  rw [trace_preimage_apply hinv (fun z ↦ ‖z‖) norm_zero E j,
    integral_indicator (hE.preimage (τ j).measurable)]

section Partition

variable (huniq : ∀ x, ∃! j, τ j x ∈ E)
include huniq

theorem trace_cover : (⋃ j, τ j ⁻¹' E) = Set.univ := by
  exact Set.eq_univ_of_forall (fun x ↦ Set.mem_iUnion.mpr (huniq x).exists)

theorem trace_disjoint : Pairwise (fun j k ↦ Disjoint (τ j ⁻¹' E) (τ k ⁻¹' E)) := by
  intro j k hjk
  exact Set.disjoint_left.mpr (fun {x} hj hk ↦ hjk ((huniq x).unique hj hk))

variable (hE : MeasurableSet E) (hinv : ∀ j x, f (τ j x) = f x)
include hE hinv

/-- The nonnegative mass identity is valid even when either side is infinite. -/
theorem tsum_lintegral_trace_enorm (μ : Measure α) :
    (∑' j, ∫⁻ x, ‖E.indicator f (τ j x)‖ₑ ∂μ) = ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hu := lintegral_iUnion (s := fun j ↦ τ j ⁻¹' E) (μ := μ)
    (fun j ↦ hE.preimage (τ j).measurable) (trace_disjoint huniq) (fun x ↦ ‖f x‖ₑ)
  rw [trace_cover huniq, Measure.restrict_univ] at hu
  refine Eq.trans (tsum_congr fun j ↦ ?_) hu.symm
  rw [trace_preimage_apply hinv (fun z ↦ ‖z‖ₑ) eNorm_zero E j,
    lintegral_indicator (hE.preimage (τ j).measurable)]

/-- Bochner summation over the partition, conditional on integrability of the total. -/
theorem hasSum_integral_trace (hf : Integrable f μ) :
    HasSum (fun j ↦ ∫ x, E.indicator f (τ j x) ∂μ) (∫ x, f x ∂μ) := by
  simp only [integral_trace_preimage hE hinv]
  have hu := hasSum_integral_iUnion (s := fun j ↦ τ j ⁻¹' E)
    (fun j ↦ hE.preimage (τ j).measurable) (trace_disjoint huniq) hf.integrableOn
  rwa [trace_cover huniq, Measure.restrict_univ] at hu

theorem hasSum_integral_trace_norm (hf : Integrable f μ) :
    HasSum (fun j ↦ ∫ x, ‖E.indicator f (τ j x)‖ ∂μ) (∫ x, ‖f x‖ ∂μ) := by
  simp only [integral_trace_norm_preimage hE hinv]
  have hu := hasSum_integral_iUnion (s := fun j ↦ τ j ⁻¹' E)
    (fun j ↦ hE.preimage (τ j).measurable) (trace_disjoint huniq) hf.norm.integrableOn
  rwa [trace_cover huniq, Measure.restrict_univ] at hu

end Partition

#print axioms tsum_trace
#print axioms tsum_trace_norm
#print axioms prod_trace
#print axioms integral_tsum_trace
#print axioms integral_tsum_trace_norm
#print axioms integral_trace_norm_map
#print axioms integral_trace_norm_preimage
#print axioms integral_trace_map
#print axioms integral_trace_preimage
#print axioms tsum_lintegral_trace_enorm
#print axioms hasSum_integral_trace
#print axioms hasSum_integral_trace_norm

end Piece09
end R22
end GoldbachBelowTwo.Hydra051.Independent
