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
namespace R24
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

namespace Unit06

/-- Each squared component is dominated by the integrable sum of squared norms. -/
theorem component_local {ι : Type} [Fintype ι] (E : ℝ → ι → ℂ) (ν : Measure ℝ)
    (hm : ∀ j, AEStronglyMeasurable (fun t ↦ E t j) ν)
    (hi : Integrable (fun t ↦ ∑ j, ‖E t j‖ ^ 2) ν) :
    ∀ j, Integrable (fun t ↦ ‖E t j‖ ^ 2) ν := by
  intro j
  refine hi.mono_nonneg ((hm j).norm.pow 2) ?_ ?_
  · exact Filter.Eventually.of_forall fun t ↦ sq_nonneg ‖E t j‖
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖E t k‖) (Finset.mem_univ j)

/-- Integrating the product in the second variable preserves a.e. strong measurability. -/
theorem measurableCoeff {α : Type} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (U : ℝ → α → ℂ) (X : α → ℂ)
    (hu : AEStronglyMeasurable (fun p : ℝ × α ↦ U p.1 p.2 * conj (X p.2)) (volume.prod μ)) :
    AEStronglyMeasurable (fun t ↦ ∫ z, U t z * conj (X z) ∂μ) volume :=
  hu.integral_prod_right'

#print axioms component_local
#print axioms measurableCoeff

end Unit06
end R24
end GoldbachBelowTwo.Hydra051.Independent
