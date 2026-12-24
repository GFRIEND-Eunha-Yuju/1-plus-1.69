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
namespace R19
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

namespace Q12

variable {f g : ℝ → ℂ}

theorem test_add (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    FoldPairs.test (f + g) := by
  have h : tsupport (f + g) ⊆ tsupport f ∪ tsupport g := tsupport_add f g
  exact ⟨hf.1.add hg.1,
    (hf.2.1.union hg.2.1).of_isClosed_subset (isClosed_tsupport _) h,
    h.trans (union_subset hf.2.2 hg.2.2)⟩

theorem test_sub (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    FoldPairs.test (f - g) := by
  have h : tsupport (f - g) ⊆ tsupport f ∪ tsupport g := tsupport_sub f g
  exact ⟨hf.1.sub hg.1,
    (hf.2.1.union hg.2.1).of_isClosed_subset (isClosed_tsupport _) h,
    h.trans (union_subset hf.2.2 hg.2.2)⟩

theorem test_smul (z : ℂ) (hf : FoldPairs.test f) : FoldPairs.test (z • f) := by
  have h : tsupport (z • f) ⊆ tsupport f := tsupport_smul_subset_right (fun _ ↦ z) f
  exact ⟨hf.1.const_smul z, hf.2.1.of_isClosed_subset (isClosed_tsupport _) h, h.trans hf.2.2⟩

theorem test_zero : FoldPairs.test (0 : ℝ → ℂ) := by
  have h : tsupport (0 : ℝ → ℂ) = ∅ := tsupport_zero
  exact ⟨contDiff_const, HasCompactSupport.zero, h.subset.trans (empty_subset _)⟩

theorem test_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℂ)
    (hu : ∀ j ∈ s, FoldPairs.test (u j)) : FoldPairs.test (∑ j ∈ s, u j) :=
  Finset.sum_induction u FoldPairs.test (fun _ _ ↦ test_add) test_zero hu

/-- Subtract the finite cardinal interpolant to annihilate every positive-index sample. -/
theorem interpolate (x : ℕ → ℝ) (δ : ℕ → ℝ → ℂ)
    (hδ : ∀ j, 0 < j → FoldPairs.test (δ j))
    (hcard : ∀ i, 0 < i → ∀ j, 0 < j → δ j (x i) = if i = j then 1 else 0)
    (hf : FoldPairs.test f) (E : Finset ℕ)
    (hE : ∀ i, i ∈ E ↔ 0 < i ∧ x i ∈ tsupport f) :
    FoldPairs.test (f - ∑ j ∈ E, f (x j) • δ j) ∧
      ∀ i, 0 < i → (f - ∑ j ∈ E, f (x j) • δ j) (x i) = 0 := by
  constructor
  · exact test_sub hf (test_sum E _ fun j hj ↦ test_smul _ (hδ j ((hE j).mp hj).1))
  intro i hi
  rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [hcard i hi i hi]
  · intro j hj hji
    simp [hcard i hi j ((hE j).mp hj).1, Ne.symm hji]
  · intro hiE
    have hout : x i ∉ tsupport f := fun hx ↦ hiE ((hE i).mpr ⟨hi, hx⟩)
    simp [image_eq_zero_of_notMem_tsupport hout]

#print axioms test_add
#print axioms test_sub
#print axioms test_smul
#print axioms test_zero
#print axioms test_sum
#print axioms interpolate

end Q12
end R19
end GoldbachBelowTwo.Hydra051.Independent
