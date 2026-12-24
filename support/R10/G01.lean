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

namespace G01

/-- Parseval's identity for a vector in the closed span of an orthonormal family in L². -/
theorem parseval {X : Type*} [MeasurableSpace X] {ι : Type} {μ : Measure X}
    {F : ι → Lp ℂ 2 μ} (hF : Orthonormal ℂ F) {x : Lp ℂ 2 μ}
    (hx : x ∈ (Submodule.span ℂ (Set.range F)).topologicalClosure) :
    HasSum (fun i ↦ ‖inner ℂ (F i) x‖ ^ 2) (‖x‖ ^ 2) := by
  let T := hF.orthogonalFamily.linearIsometry
  have hr : LinearMap.range T.toLinearMap =
      (Submodule.span ℂ (Set.range F)).topologicalClosure := by
    rw [show T = hF.orthogonalFamily.linearIsometry from rfl,
      hF.orthogonalFamily.range_linearIsometry]
    simp [← LinearMap.span_singleton_eq_range, ← Submodule.span_iUnion]
  rw [← hr] at hx
  obtain ⟨f, hf⟩ := hx
  change T f = x at hf
  subst x
  have hsingle (i : ι) : T (lp.single 2 i 1) = F i := by
    exact (hF.orthogonalFamily.linearIsometry_apply_single (i := i) 1).trans
      (by rw [LinearIsometry.toSpanSingleton_apply, one_smul])
  have hcoeff (i : ι) : inner ℂ (F i) (T f) = f i := by
    rw [← hsingle i, T.inner_map_map, lp.inner_single_left]
    simp
  simp only [hcoeff, T.norm_map]
  simpa [Real.rpow_two] using lp.hasSum_norm (by simp) f

#print axioms G01.parseval

end G01
end R10
end GoldbachBelowTwo.Hydra051.Independent
