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

namespace Piece08

open scoped ENNReal

variable {ι α : Type*} [Countable ι] [MeasurableSpace α]
  {μ ν : Measure α} {g : ι → α → α} {f : α → ℂ}

/-- Unfold the extended norm before imposing any integrability assumption. -/
theorem lintegral_tsum_eNorm_map (hg : ∀ i, Measurable (g i))
    (hμ : Measure.sum (fun i ↦ μ.map (g i)) = ν) (hf : Measurable f) :
    (∫⁻ z, ∑' i, ‖f (g i z)‖ₑ ∂μ) = ∫⁻ z, ‖f z‖ₑ ∂ν := by
  rw [← hμ, lintegral_sum_measure,
    lintegral_tsum (f := fun i z ↦ ‖f (g i z)‖ₑ) (fun i ↦ (hf.comp (hg i)).eNorm.aemeasurable)]
  exact tsum_congr fun i ↦ (lintegral_map hf.eNorm (hg i)).symm

/-- Unfold a complex integral over a countable sum of pushforward measures. -/
theorem integrable_integral_tsum_map (hg : ∀ i, Measurable (g i))
    (hμ : Measure.sum (fun i ↦ μ.map (g i)) = ν) (hf : Measurable f)
    (hfi : Integrable f ν) :
    Integrable (fun z ↦ ∑' i, f (g i z)) μ ∧
      (∫ z, ∑' i, f (g i z) ∂μ) = ∫ z, f z ∂ν := by
  constructor
  · have hm : Measurable (fun z ↦ ∑' i, f (g i z)) :=
      Measurable.tsum (f := fun i z ↦ f (g i z)) fun i ↦ hf.comp (hg i)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    calc
      _ ≤ ∫⁻ z, ∑' i, ‖f (g i z)‖ₑ ∂μ := lintegral_mono fun z ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∫⁻ z, ‖f z‖ₑ ∂ν := lintegral_tsum_eNorm_map hg hμ hf
      _ < (⊤ : ℝ≥0∞) := hfi.hasFiniteIntegral
  · rw [← hμ] at hfi ⊢
    have hi : ∀ i, Integrable (fun z ↦ f (g i z)) μ :=
      fun i ↦ (hfi.mono_measure (Measure.le_sum _ i)).comp_measurable (hg i)
    have hs : Summable (fun i ↦ ∫ z, ‖f (g i z)‖ ∂μ) := by
      refine hfi.summable_integral.congr fun i ↦ ?_
      exact integral_map (hg i).aemeasurable hf.norm.aestronglyMeasurable
    rw [← integral_tsum_of_summable_integral_norm hi hs, integral_sum_measure hfi]
    exact tsum_congr fun i ↦ (integral_map (hg i).aemeasurable hf.aestronglyMeasurable).symm

/-- Summability ensures the real norm series records the full extended norm sum. -/
theorem integrable_of_integrable_tsum_norm_map (hg : ∀ i, Measurable (g i))
    (hμ : Measure.sum (fun i ↦ μ.map (g i)) = ν) (hf : Measurable f)
    (hint : Integrable (fun z ↦ ∑' i, ‖f (g i z)‖) μ)
    (hs : ∀ z, Summable (fun i ↦ ‖f (g i z)‖)) : Integrable f ν := by
  have hnonneg : 0 ≤ᵐ[μ] (fun z ↦ ∑' i, ‖f (g i z)‖) :=
    ae_of_all μ fun z ↦ tsum_nonneg fun i ↦ norm_nonneg _
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, ← lintegral_tsum_eNorm_map hg hμ hf]
  refine lt_of_eq_of_lt ?_ ((hasFiniteIntegral_iff_ofReal hnonneg).mp hint.hasFiniteIntegral)
  refine lintegral_congr fun z ↦ ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ norm_nonneg _) (hs z)]
  simp only [ofReal_norm]

#print axioms integrable_integral_tsum_map
#print axioms integrable_of_integrable_tsum_norm_map

end Piece08
end R22
end GoldbachBelowTwo.Hydra051.Independent
