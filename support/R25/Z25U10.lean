import CuspPatch24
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
namespace R25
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
namespace Lemma10

/-- A uniform bound on the finite windows passes to the full discrete and continuous energy. -/
theorem window_upper {ι : Type} [Fintype ι] (D : ℕ → ℂ) (E : ℝ → ι → ℂ) (S : ℕ → Set ℝ)
    (hs : AECover volume atTop S) (M : ℝ)
    (hm : ∀ j, AEStronglyMeasurable (fun t ↦ E t j) volume)
    (hi : ∀ j (N : ℕ), IntegrableOn (fun t ↦ ‖E t j‖ ^ 2) (S N))
    (hb : ∀ N, Window24.cut D E S N ≤ M) :
    Summable (fun i ↦ ‖D i‖ ^ 2) ∧ (∀ j, MemLp (fun t ↦ E t j) 2 volume) ∧
      ((∑' i, ‖D i‖ ^ 2) + 1 / (4 * Real.pi) * (∫ t : ℝ, ∑ j, ‖E t j‖ ^ 2) ≤ M) := by
  have nonneg (t : ℝ) : 0 ≤ ∑ j, ‖E t j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd : Summable (fun i ↦ ‖D i‖ ^ 2) := by
    refine Part14.bounded_sum (P := M) (fun N ↦ ?_)
    apply le_trans _ (hb N)
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (integral_nonneg nonneg))
  have hi' (N : ℕ) : IntegrableOn (fun t ↦ ∑ j, ‖E t j‖ ^ 2) (S N) :=
    integrable_finsetSum Finset.univ (f := fun j t ↦ ‖E t j‖ ^ 2) (fun j _ ↦ hi j N)
  have hI : Integrable (fun t ↦ ∑ j, ‖E t j‖ ^ 2) volume := by
    apply hs.integrable_of_integral_bounded_of_nonneg_ae (M / (1 / (4 * Real.pi))) hi'
      (ae_of_all _ nonneg)
    refine Eventually.of_forall fun N ↦ ?_
    refine (le_div_iff₀ (by positivity : 0 < 1 / (4 * Real.pi))).mpr ?_
    rw [mul_comm]
    exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hb N)
  have he (j) : MemLp (fun t ↦ E t j) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (hm j)).mpr (Unit06.component_local E volume hm hI j)
  have hlim : Tendsto (Window24.cut D E S) atTop
      (𝓝 ((∑' i, ‖D i‖ ^ 2) + 1 / (4 * Real.pi) * (∫ t : ℝ, ∑ j, ‖E t j‖ ^ 2))) :=
    (Part14.tsum_norm_sq hd).add
      ((hs.integral_tendsto_of_countably_generated hI).const_mul (1 / (4 * Real.pi)))
  exact ⟨hd, he, le_of_tendsto hlim (Eventually.of_forall hb)⟩

#print axioms window_upper
end Lemma10
end R25
end GoldbachBelowTwo.Hydra051.Independent
