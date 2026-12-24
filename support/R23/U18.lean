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

namespace Part18

/-- The mixed trace bound controls the discrete sum and each continuous component. -/
theorem component_bound {ι : Type} [Fintype ι] (d : ℕ → ℂ) (e : ℝ → ι → ℂ)
    (hi : ∀ j (N : ℕ), IntegrableOn (fun t ↦ ‖e t j‖ ^ 2) (Icc (-(N : ℝ)) N))
    {P : ℝ} (h : ∀ N : ℕ, (∑ i ∈ Finset.range N, ‖d i‖ ^ 2) +
      (1 / (4 * Real.pi)) * (∫ t in Icc (-(N : ℝ)) N, ∑ j, ‖e t j‖ ^ 2) ≤ P) :
    (∀ N : ℕ, (∑ i ∈ Finset.range N, ‖d i‖ ^ 2) ≤ P) ∧
      ∀ j (N : ℕ), (∫ t in Icc (-(N : ℝ)) N, ‖e t j‖ ^ 2) ≤ 4 * Real.pi * P := by
  have hπ : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  constructor
  · intro N
    apply le_trans _ (h N)
    apply le_add_of_nonneg_right
    exact mul_nonneg (div_nonneg zero_le_one hπ.le)
      (setIntegral_nonneg measurableSet_Icc fun t _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖e t j‖)
  · intro j N
    have htotal : (∫ t in Icc (-(N : ℝ)) N, ∑ k, ‖e t k‖ ^ 2) ≤ 4 * Real.pi * P := by
      rw [← inv_mul_le_iff₀ hπ, ← one_div]
      apply le_trans _ (h N)
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖d i‖)
    have hsum : IntegrableOn (fun t ↦ ∑ k, ‖e t k‖ ^ 2) (Icc (-(N : ℝ)) N) :=
      integrable_finsetSum Finset.univ (f := fun k t ↦ ‖e t k‖ ^ 2) (fun k _ ↦ hi k N)
    apply le_trans _ htotal
    apply setIntegral_mono (hi j N) hsum
    intro t
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖e t k‖) (Finset.mem_univ j)

#print axioms component_bound

end Part18
end R23
end GoldbachBelowTwo.Hydra051.Independent
