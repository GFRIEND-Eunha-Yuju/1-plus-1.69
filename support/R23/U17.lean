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
namespace R23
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

namespace Part17

/-- Enlarging both truncations increases the sum of the two nonnegative components. -/
theorem mono_components {ι : Type} [Fintype ι] (d : ℕ → ℂ) (e : ℝ → ι → ℂ)
    (hi : ∀ j (N : ℕ), IntegrableOn (fun t ↦ ‖e t j‖ ^ 2) (Icc (-(N : ℝ)) N)) :
    Monotone (fun N : ℕ ↦ (∑ i ∈ Finset.range N, ‖d i‖ ^ 2) +
      (1 / (4 * Real.pi)) * (∫ t in Icc (-(N : ℝ)) N, ∑ j, ‖e t j‖ ^ 2)) := by
  intro m n hmn
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      (fun i _ _ ↦ sq_nonneg ‖d i‖)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply setIntegral_mono_set
    · exact integrable_finsetSum Finset.univ (f := fun j t ↦ ‖e t j‖ ^ 2) (fun j _ ↦ hi j n)
    · exact Eventually.of_forall fun t ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖e t j‖
    · have h : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      exact Eventually.of_forall fun _ ht ↦ Icc_subset_Icc (neg_le_neg h) h ht

#print axioms mono_components

end Part17
end R23
end GoldbachBelowTwo.Hydra051.Independent
