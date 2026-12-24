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

namespace Part19

/-- Finiteness of the truncated trace gives local integrability of each squared norm
and recovers the real integral of their sum. -/
theorem local_of_finite {ι : Type} [Fintype ι] (e : ℝ → ι → ℂ)
    (hm : ∀ j, AEStronglyMeasurable (fun t ↦ e t j) volume)
    (h : ∀ N : ℕ, (∫⁻ t in Icc (-(N : ℝ)) N, ∑ j, ENNReal.ofReal (‖e t j‖ ^ 2)) ≠ ⊤) :
    (∀ j (N : ℕ), IntegrableOn (fun t ↦ ‖e t j‖ ^ 2) (Icc (-(N : ℝ)) N)) ∧
    ∀ N : ℕ, (∫⁻ t in Icc (-(N : ℝ)) N, ∑ j, ENNReal.ofReal (‖e t j‖ ^ 2)).toReal =
      ∫ t in Icc (-(N : ℝ)) N, ∑ j, ‖e t j‖ ^ 2 := by
  have hi : ∀ j (N : ℕ), IntegrableOn (fun t ↦ ‖e t j‖ ^ 2) (Icc (-(N : ℝ)) N) := by
    intro j N
    refine ⟨((hm j).norm.pow 2).restrict, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t ↦ sq_nonneg ‖e t j‖)).2
    refine lt_of_le_of_lt (lintegral_mono ?_) (lt_top_iff_ne_top.mpr (h N))
    intro t
    exact Finset.single_le_sum (f := fun i ↦ ENNReal.ofReal (‖e t i‖ ^ 2))
      (fun _ _ ↦ bot_le) (Finset.mem_univ j)
  refine ⟨hi, fun N ↦ ?_⟩
  have hs : IntegrableOn (fun t ↦ ∑ j, ‖e t j‖ ^ 2) (Icc (-(N : ℝ)) N) :=
    integrable_finsetSum (f := fun j t ↦ ‖e t j‖ ^ 2) Finset.univ (fun j _ ↦ hi j N)
  have hn : ∀ t : ℝ, 0 ≤ ∑ j, ‖e t j‖ ^ 2 :=
    fun t ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖e t j‖
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hs.aestronglyMeasurable]
  refine congrArg ENNReal.toReal (lintegral_congr fun t ↦ ?_)
  exact (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun j ↦ ‖e t j‖ ^ 2)
    (fun j _ ↦ sq_nonneg ‖e t j‖)).symm

#print axioms local_of_finite

end Part19
end R23
end GoldbachBelowTwo.Hydra051.Independent
