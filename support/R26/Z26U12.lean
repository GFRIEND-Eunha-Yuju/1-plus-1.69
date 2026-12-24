import FrontR25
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
namespace R26
open R25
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
namespace Lemma12

/-- A bounded measurable kernel preserves integrability of a separated product. -/
theorem prod_bound {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α → ℂ) (g : β → ℂ) (K : α × β → ℂ)
    (hf : Integrable f μ) (hg : Integrable g ν)
    (hm : AEStronglyMeasurable K (μ.prod ν)) {M : ℝ}
    (h : ∀ᵐ p ∂μ.prod ν, ‖K p‖ ≤ M) :
    Integrable (fun p ↦ f p.1 * conj (g p.2) * K p) (μ.prod ν) := by
  have hc : Integrable (fun y ↦ conj (g y)) ν := by
    refine hg.mono (Complex.continuous_conj.comp_aestronglyMeasurable hg.1) ?_
    exact Eventually.of_forall fun y ↦ (Complex.norm_conj (g y)).le
  exact (hf.mul_prod hc).mul_bdd hm h

/-- The integral of the absolute value is bounded by the product of the two L¹ norms times M. -/
theorem integral_norm_prod_bound {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α → ℂ) (g : β → ℂ) (K : α × β → ℂ)
    (hf : Integrable f μ) (hg : Integrable g ν)
    (hm : AEStronglyMeasurable K (μ.prod ν)) {M : ℝ}
    (h : ∀ᵐ p ∂μ.prod ν, ‖K p‖ ≤ M) :
    (∫ p, ‖f p.1 * conj (g p.2) * K p‖ ∂μ.prod ν) ≤
      (∫ x, ‖f x‖ ∂μ) * (∫ y, ‖g y‖ ∂ν) * M := by
  calc
    _ ≤ ∫ p, ‖f p.1‖ * ‖g p.2‖ * M ∂μ.prod ν := by
      refine integral_mono_ae (prod_bound μ ν f g K hf hg hm h).norm
        ((hf.norm.mul_prod hg.norm).mul_const M) ?_
      filter_upwards [h] with p hp
      rw [norm_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left hp (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by
      rw [integral_mul_const, integral_prod_mul (fun x ↦ ‖f x‖) (fun y ↦ ‖g y‖)]

/-- The corresponding estimate for the norm of the complex integral. -/
theorem norm_integral_prod_bound {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α → ℂ) (g : β → ℂ) (K : α × β → ℂ)
    (hf : Integrable f μ) (hg : Integrable g ν)
    (hm : AEStronglyMeasurable K (μ.prod ν)) {M : ℝ}
    (h : ∀ᵐ p ∂μ.prod ν, ‖K p‖ ≤ M) :
    ‖∫ p, f p.1 * conj (g p.2) * K p ∂μ.prod ν‖ ≤
      (∫ x, ‖f x‖ ∂μ) * (∫ y, ‖g y‖ ∂ν) * M :=
  (norm_integral_le_integral_norm _).trans (integral_norm_prod_bound μ ν f g K hf hg hm h)

#print axioms prod_bound
#print axioms integral_norm_prod_bound
#print axioms norm_integral_prod_bound

end Lemma12
end R26
end GoldbachBelowTwo.Hydra051.Independent
