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
namespace R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace L07
open WitnessMove Paper39 P39

variable {q : ℕ} (C : Spatial.CuspBasis q) (F G : ℕ → ℝ)

/-- Regroup a finite union of whole eigenspaces, retaining all row multiplicities. -/
theorem sum_blocks (s : Finset ℕ) (p : ℝ → Prop) (hs : ∀ i, i ∈ s ↔ p (C.ev i)) :
    ∑ i ∈ s, F i = ∑ a ∈ s.image C.ev, ∑' i : H17.Block C a, F i := by
  have maps : ∀ i ∈ s, C.ev i ∈ s.image C.ev := fun _ hi ↦ Finset.mem_image_of_mem C.ev hi
  rw [← Finset.sum_fiberwise_of_maps_to maps F]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
  let : Fintype (H17.Block C (C.ev j)) := (H17.finite_block C (C.ev j)).fintype
  rw [tsum_fintype]
  refine Finset.sum_subtype (p := fun i ↦ i ∈ C.ev ⁻¹' {C.ev j}) _ (fun i ↦ ?_) F
  rw [Finset.mem_filter]
  change (i ∈ s ∧ C.ev i = C.ev j) ↔ C.ev i = C.ev j
  exact ⟨And.right, fun e ↦ ⟨(hs i).mpr (e.symm ▸ (hs j).mp hj), e⟩⟩

/-- Transfer an identity on each block to any finite selection by eigenvalue. -/
theorem window (s : Finset ℕ) (p : ℝ → Prop) (hs : ∀ i, i ∈ s ↔ p (C.ev i))
    (h : ∀ a : ℝ, (∑' i : H17.Block C a, F i) = ∑' i : H17.Block C a, G i) :
    ∑ i ∈ s, F i = ∑ i ∈ s, G i := by
  rw [sum_blocks C F s p hs, sum_blocks C G s p hs]
  exact Finset.sum_congr rfl fun a _ ↦ h a

/-- A common eigenvalue weight is constant on each finite block. -/
theorem weight_blocks (w : ℝ → ℝ)
    (h : ∀ a : ℝ, (∑' i : H17.Block C a, F i) = ∑' i : H17.Block C a, G i)
    (a : ℝ) :
    (∑' i : H17.Block C a, w (C.ev i) * F i) = ∑' i : H17.Block C a, w (C.ev i) * G i := by
  let : Fintype (H17.Block C a) := (H17.finite_block C a).fintype
  have he : ∀ i : H17.Block C a, C.ev i = a := fun i ↦ i.property
  simpa only [tsum_fintype, Finset.mul_sum, he] using congrArg (w a * ·) (h a)

/-- The weighted form for any finite union selected by a predicate on eigenvalues. -/
theorem window_weighted (s : Finset ℕ) (p : ℝ → Prop) (hs : ∀ i, i ∈ s ↔ p (C.ev i))
    (w : ℝ → ℝ)
    (h : ∀ a : ℝ, (∑' i : H17.Block C a, F i) = ∑' i : H17.Block C a, G i) :
    ∑ i ∈ s, w (C.ev i) * F i = ∑ i ∈ s, w (C.ev i) * G i :=
  window C (fun i ↦ w (C.ev i) * F i) (fun i ↦ w (C.ev i) * G i) s p hs
    (weight_blocks C F G w h)

/-- The closed spectral window of G17.Maass129, for any real upper bound. -/
theorem closed_window (K : ℝ) (s : Finset ℕ) (hs : ∀ i, i ∈ s ↔ ‖spec (C.ev i)‖ ≤ K)
    (h : ∀ a : ℝ, (∑' i : H17.Block C a, F i) = ∑' i : H17.Block C a, G i) :
    ∑ i ∈ s, F i = ∑ i ∈ s, G i :=
  window C F G s (fun a ↦ ‖spec a‖ ≤ K) hs h

/-- Closed spectral windows with an arbitrary common eigenvalue weight. -/
theorem closed_window_weighted (K : ℝ) (s : Finset ℕ) (hs : ∀ i, i ∈ s ↔ ‖spec (C.ev i)‖ ≤ K)
    (w : ℝ → ℝ)
    (h : ∀ a : ℝ, (∑' i : H17.Block C a, F i) = ∑' i : H17.Block C a, G i) :
    ∑ i ∈ s, w (C.ev i) * F i = ∑ i ∈ s, w (C.ev i) * G i :=
  window_weighted C F G s (fun a ↦ ‖spec a‖ ≤ K) hs w h

variable [NeZero q]

/-- The roster cutoff includes either every row of an eigenvalue or none of them. -/
theorem cut (m : ℕ)
    (h : ∀ a : ℝ, (∑' i : H17.Block C a, F i) = ∑' i : H17.Block C a, G i) :
    ∑ i ∈ C.rows.cut m, F i = ∑ i ∈ C.rows.cut m, G i := by
  refine closed_window C F G m _ (fun i ↦ ?_) h
  rw [Spatial.Roster.cut, Set.Finite.mem_toFinset]
  rfl

/-- The same cutoff identity with an arbitrary common real weight on eigenvalues. -/
theorem cut_weighted (m : ℕ) (w : ℝ → ℝ)
    (h : ∀ a : ℝ, (∑' i : H17.Block C a, F i) = ∑' i : H17.Block C a, G i) :
    ∑ i ∈ C.rows.cut m, w (C.ev i) * F i = ∑ i ∈ C.rows.cut m, w (C.ev i) * G i :=
  cut C (fun i ↦ w (C.ev i) * F i) (fun i ↦ w (C.ev i) * G i) m (weight_blocks C F G w h)

#print axioms sum_blocks
#print axioms window
#print axioms weight_blocks
#print axioms window_weighted
#print axioms closed_window
#print axioms closed_window_weighted
#print axioms cut
#print axioms cut_weighted

end L07
end R15
end GoldbachBelowTwo.Hydra051.Independent
