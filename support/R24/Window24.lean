import V06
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
namespace R24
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
namespace Window24
variable {ι : Type} [Fintype ι]

def cut (D : ℕ → ℂ) (E : ℝ → ι → ℂ) (S : ℕ → Set ℝ) (N : ℕ) :=
  (∑ i ∈ Finset.range N, ‖D i‖^2) + 1/(4*Real.pi) * (∫ t in S N, ∑ j, ‖E t j‖^2)

theorem complete (D : ℕ → ℂ) (E : ℝ → ι → ℂ) (S : ℕ → Set ℝ)
    (hs : AECover volume atTop S) (M : ℝ)
    (hm : ∀ j, AEStronglyMeasurable (fun t => E t j) volume)
    (hi : ∀ j (N : ℕ), IntegrableOn (fun t => ‖E t j‖^2) (S N))
    (hl : Tendsto (cut D E S) atTop (𝓝 M)) : Parse23.exactNorm D E M := by
  have ub : ∀ᶠ N in atTop, cut D E S N ≤ M+1 :=
    hl.eventually (ge_mem_nhds (by linarith))
  have nonneg (t : ℝ) : 0 ≤ ∑ j, ‖E t j‖^2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hd : Summable (fun i => ‖D i‖^2) := by
    refine Part14.bounded_sum (P := M+1) (fun N => ?_)
    obtain ⟨k,kN,hk⟩ := ((eventually_ge_atTop N).and ub).exists
    apply le_trans _ hk
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono kN)
      (fun _ _ _ => sq_nonneg _)) ?_
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (integral_nonneg nonneg))
  have hi' (N : ℕ) : IntegrableOn (fun t => ∑ j, ‖E t j‖^2) (S N) :=
    integrable_finsetSum Finset.univ (f := fun j t => ‖E t j‖^2) (fun j _ => hi j N)
  have hI : Integrable (fun t => ∑ j, ‖E t j‖^2) volume := by
    apply hs.integrable_of_integral_bounded_of_nonneg_ae ((M+1)/(1/(4*Real.pi))) hi'
      (ae_of_all _ nonneg)
    filter_upwards [ub] with k hk
    refine (le_div_iff₀ (by positivity : 0 < 1/(4*Real.pi))).mpr ?_
    rw [mul_comm]
    exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => sq_nonneg _)) hk
  have he (j) : MemLp (fun t => E t j) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (hm j)).mpr (Unit06.component_local E volume hm hI j)
  exact ⟨hd,he,tendsto_nhds_unique hl ((Part14.tsum_norm_sq hd).add
    ((hs.integral_tendsto_of_countably_generated hI).const_mul _))⟩
#print axioms complete
end Window24
end R24
end GoldbachBelowTwo.Hydra051.Independent
