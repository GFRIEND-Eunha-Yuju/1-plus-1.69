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
namespace R21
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

namespace Cell26

variable {ι X : Type*} {M : ℝ}

/-- A complex sum supported on at most M indices satisfies the squared Cauchy–Schwarz bound. -/
theorem norm_tsum_sq_le_of_multiplicity (a : ι → ℂ)
    (hmult : ∃ s : Finset ι, (s.card : ℝ) ≤ M ∧ ∀ i, i ∉ s → a i = 0) :
    ‖∑' i, a i‖ ^ 2 ≤ M * ∑' i, ‖a i‖ ^ 2 := by
  obtain ⟨s, hcard, hz⟩ := hmult
  have hz' : ∀ i ∉ s, ‖a i‖ ^ 2 = 0 := fun i hi ↦ by simp [hz i hi]
  rw [tsum_eq_sum hz, tsum_eq_sum hz']
  calc
    ‖∑ i ∈ s, a i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s a) 2
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, ‖a i‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖a i‖)
    _ ≤ M * ∑ i ∈ s, ‖a i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Bounded pointwise multiplicity controls the L² integral of the sum. The finite support
may vary with the point, with no measurability requirement on its choice. -/
theorem memLp_two_tsum_and_integral_le_of_multiplicity [MeasurableSpace X] {μ : Measure X}
    (f : ι → X → ℂ)
    (hmult : ∀ x, ∃ s : Finset ι, (s.card : ℝ) ≤ M ∧ ∀ i, i ∉ s → f i x = 0)
    (hU : Integrable (fun x ↦ ∑' i, ‖f i x‖ ^ 2) μ)
    (hV : AEStronglyMeasurable (fun x ↦ ∑' i, f i x) μ) :
    MemLp (fun x ↦ ∑' i, f i x) 2 μ ∧
      (∫ x, ‖∑' i, f i x‖ ^ 2 ∂μ) ≤ M * (∫ x, ∑' i, ‖f i x‖ ^ 2 ∂μ) := by
  have hbound : ∀ x, ‖∑' i, f i x‖ ^ 2 ≤ M * ∑' i, ‖f i x‖ ^ 2 :=
    fun x ↦ norm_tsum_sq_le_of_multiplicity (fun i ↦ f i x) (hmult x)
  have hmajor := hU.const_mul M
  have hsq : Integrable (fun x ↦ ‖∑' i, f i x‖ ^ 2) μ :=
    hmajor.mono_nonneg (hV.norm.pow 2) (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ hbound)
  refine ⟨(memLp_two_iff_integrable_sq_norm hV).2 hsq, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hsq hmajor hbound

#print axioms norm_tsum_sq_le_of_multiplicity
#print axioms memLp_two_tsum_and_integral_le_of_multiplicity

end Cell26
end R21
end GoldbachBelowTwo.Hydra051.Independent
