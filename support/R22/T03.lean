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

namespace Piece03

/-- A countable cover by measure-preserving copies of a measurable tile gives a
decomposition of the measure when the copies are unique off a null part of the tile.
The core need not be measurable. -/
theorem sum_map_restrict_of_tiling {α ι : Type*} [MeasurableSpace α] [Countable ι]
    (μ : Measure α) {D D' : Set α} (hD : MeasurableSet D) (_hsub : D' ⊆ D)
    (hnull : μ (D \ D') = 0) (g : ι → α ≃ᵐ α)
    (hg : ∀ i, MeasurePreserving (g i) μ μ)
    (hcover : ∀ x, ∃ i, (g i).symm x ∈ D)
    (huniq : ∀ x i j, (g i).symm x ∈ D' → (g j).symm x ∈ D' → i = j) :
    Measure.sum (fun i ↦ Measure.map (g i) (μ.restrict D)) = μ := by
  apply Measure.ext
  intro s hs
  let f : ι → Set α := fun i ↦ s ∩ (g i).symm ⁻¹' D
  have hmeas : ∀ i, MeasurableSet (f i) :=
    fun i ↦ hs.inter ((g i).symm.measurable hD)
  have hUnion : (⋃ i, f i) = s := by
    refine Set.Subset.antisymm (iUnion_subset fun i ↦ inter_subset_left) ?_
    intro x hx
    obtain ⟨i, hi⟩ := hcover x
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  have hbad (i : ι) : μ ((g i).symm ⁻¹' (D \ D')) = 0 :=
    (MeasurePreserving.symm (g i) (hg i)).preimage_null hnull
  have hdisj : Pairwise (fun i j ↦ AEDisjoint μ (f i) (f j)) := by
    intro i j hij
    refine measure_mono_null ?_ (measure_union_null (hbad i) (hbad j))
    rintro x ⟨⟨_, hi⟩, ⟨_, hj⟩⟩
    by_cases hx : (g i).symm x ∈ D'
    · exact Or.inr ⟨hj, fun hy ↦ hij (huniq x i j hx hy)⟩
    · exact Or.inl ⟨hi, hx⟩
  rw [Measure.sum_apply _ hs]
  calc
    _ = ∑' i, μ (f i) := by
      refine tsum_congr fun i ↦ ?_
      rw [Measure.map_apply (g i).measurable hs, Measure.restrict_apply ((g i).measurable hs),
        ← (hg i).measure_preimage_equiv (f i)]
      congr 1
      ext x
      simp [f]
    _ = μ (⋃ i, f i) := (measure_iUnion₀ hdisj (fun i ↦ (hmeas i).nullMeasurableSet)).symm
    _ = μ s := by rw [hUnion]

#print axioms sum_map_restrict_of_tiling

end Piece03
end R22
end GoldbachBelowTwo.Hydra051.Independent
