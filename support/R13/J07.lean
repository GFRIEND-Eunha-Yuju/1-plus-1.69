import Review12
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace J07

/-- Reindex a finite family of complex series and collect the finite weights in each fiber. -/
theorem sum_transfer {I K A : Type*} [Fintype I] [Fintype K]
    {B X : K → Type*} [∀ j, Fintype (B j)]
    {F : I → A → ℂ} {f : I → ℂ} {G : (j : K) → X j → ℂ} {g : K → ℂ}
    (c : (j : K) → B j → ℂ) (e : (Σ j : K, B j × X j) ≃ I × A)
    (hF : ∀ i, HasSum (F i) (f i)) (hG : ∀ j, HasSum (G j) (g j))
    (he : ∀ j b x, F (e ⟨j, (b, x)⟩).1 (e ⟨j, (b, x)⟩).2 = c j b * G j x) :
    ∑ i, f i = ∑ j, (∑ b, c j b) * g j := by
  let H : I × A → ℂ := fun p ↦ F p.1 p.2
  have hH : Summable H := by
    apply Summable.of_norm
    refine (summable_prod_of_nonneg (f := fun p ↦ ‖H p‖) (fun _ ↦ norm_nonneg _)).2
      ⟨fun i ↦ summable_norm_iff.mpr (hF i).summable, (hasSum_fintype _).summable⟩
  have hE : Summable (H ∘ e) := e.summable_iff.mpr hH
  calc
    ∑ i, f i = ∑' p, H p :=
      ((hH.hasSum.prod_fiberwise (g := f) hF).unique (hasSum_fintype f)).symm
    _ = ∑' q, (H ∘ e) q := (e.tsum_eq H).symm
    _ = ∑' j, ∑' p : B j × X j, (H ∘ e) ⟨j, p⟩ := hE.tsum_sigma
    _ = ∑ j, (∑ b, c j b) * g j := by
      rw [tsum_fintype]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hE.sigma_factor j).tsum_prod, tsum_fintype, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Function.comp_apply, H, he]
      exact ((hG j).mul_left (c j b)).tsum_eq

#print axioms sum_transfer

end J07
end R13
end GoldbachBelowTwo.Hydra051.Independent
