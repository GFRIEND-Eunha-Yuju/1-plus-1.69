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

namespace Lemma13

variable {ι : Type} [Fintype ι]

private theorem energy_integrable (E : ℝ → ι → ℂ)
    (he : ∀ j, MemLp (fun t => E t j) 2 volume) :
    Integrable (fun t => ∑ j, ‖E t j‖ ^ 2) volume :=
  integrable_finsetSum Finset.univ (f := fun j t => ‖E t j‖ ^ 2)
    fun j _ => (he j).norm.integrable_sq

private theorem energy_nonneg (E : ℝ → ι → ℂ) (t : ℝ) :
    0 ≤ ∑ j, ‖E t j‖ ^ 2 :=
  Finset.sum_nonneg fun j _ => sq_nonneg ‖E t j‖

theorem energy_mono (E : ℝ → ι → ℂ)
    (he : ∀ j, MemLp (fun t => E t j) 2 volume)
    {S T : Set ℝ} (hs : S ⊆ T) :
    (∫ t in S, ∑ j, ‖E t j‖ ^ 2) ≤ ∫ t in T, ∑ j, ‖E t j‖ ^ 2 :=
  setIntegral_mono_set (energy_integrable E he).integrableOn
    (Eventually.of_forall (energy_nonneg E)) (Eventually.of_forall fun _ hx => hs hx)

theorem tail_vanish (E : ℝ → ι → ℂ)
    (he : ∀ j, MemLp (fun t => E t j) 2 volume)
    (S : Set ℝ) (T : ℕ → Set ℝ) (ht : AECover volume atTop T) :
    Tendsto (fun N => ∫ t in S ∩ (T N)ᶜ, ∑ j, ‖E t j‖ ^ 2) atTop (𝓝 0) := by
  have hi := energy_integrable E he
  have hlim := (tendsto_const_nhds (x := ∫ t, ∑ j, ‖E t j‖ ^ 2)).sub
    (ht.integral_tendsto_of_countably_generated hi)
  rw [sub_self] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · exact fun _ => integral_nonneg (energy_nonneg E)
  · intro N
    exact (energy_mono E he (S := S ∩ (T N)ᶜ) (T := (T N)ᶜ) inter_subset_right).trans_eq
      (setIntegral_compl (ht.measurableSet N) hi)

#print axioms energy_mono
#print axioms tail_vanish

end Lemma13
end R25
end GoldbachBelowTwo.Hydra051.Independent
