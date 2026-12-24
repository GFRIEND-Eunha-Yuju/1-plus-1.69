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
namespace Piece04

/-- A measurable set meeting each indexed family of images exactly once recovers the
sum of the original pushforwards for every invariant measurable observable. -/
theorem sum_map_eq_map_restrict_of_unique_tile
    {G ι α β : Type*} [Countable G] [MeasurableSpace α] [MeasurableSpace β]
    (ν : ι → Measure α) (τ : G → α ≃ᵐ α) (f : α → β) (μ : Measure α) (E : Set α)
    (hf : Measurable f) (hinv : ∀ j x, f (τ j x) = f x)
    (hμ : μ = Measure.sum (fun p : ι × G ↦ (ν p.1).map (τ p.2)))
    (hE : MeasurableSet E) (htile : ∀ x, ∃! j : G, τ j x ∈ E) :
    Measure.sum (fun i ↦ (ν i).map f) = (μ.restrict E).map f := by
  refine Measure.ext fun s hs ↦ ?_
  let A (j : G) : Set α := τ j ⁻¹' (f ⁻¹' s ∩ E)
  have hmeas : MeasurableSet (f ⁻¹' s ∩ E) := (hf hs).inter hE
  have hdisj : Pairwise (fun j k ↦ Disjoint (A j) (A k)) := by
    intro j k hjk
    refine Set.disjoint_left.mpr ?_
    intro x hxj hxk
    exact hjk ((htile x).unique hxj.2 hxk.2)
  have hcover : f ⁻¹' s = ⋃ j, A j := by
    ext x
    simp only [A, mem_iUnion, mem_preimage, mem_inter_iff, hinv]
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := (htile x).exists
      exact ⟨j, hx, hj⟩
    · rintro ⟨j, hx, _⟩
      exact hx
  rw [Measure.sum_apply _ hs, Measure.map_apply hf hs, Measure.restrict_apply (hf hs),
    hμ, Measure.sum_apply _ hmeas, tsum_prod']
  refine tsum_congr fun i ↦ ?_
  calc
    (ν i).map f s = ν i (f ⁻¹' s) := Measure.map_apply hf hs
    _ = ν i (⋃ j, A j) := by rw [hcover]
    _ = ∑' j, ν i (A j) := measure_iUnion hdisj (fun j ↦ (τ j).measurable hmeas)
    _ = _ := tsum_congr fun j ↦ ((τ j).map_apply (μ := ν i) (f ⁻¹' s ∩ E)).symm

#print axioms sum_map_eq_map_restrict_of_unique_tile

end Piece04
end R22
end GoldbachBelowTwo.Hydra051.Independent
