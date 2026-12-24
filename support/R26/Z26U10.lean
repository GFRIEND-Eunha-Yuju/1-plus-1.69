import FrontR25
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
namespace R26
open R25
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

/-- The portion of a band lying at or above the positive cutoff. -/
def J (S : Set ℝ) (N : ℕ) : Set ℝ := S ∩ Ici ((N + 1 : ℝ)⁻¹)

theorem J_subset (S : Set ℝ) (N : ℕ) : J S N ⊆ S :=
  inter_subset_left

theorem mono (S : Set ℝ) : Monotone (J S) := by
  intro M N hMN t ht
  have h : (M : ℝ) + 1 ≤ (N : ℝ) + 1 := add_le_add_left (Nat.cast_le.mpr hMN) _
  exact ⟨ht.1, (inv_anti₀ (by positivity) h).trans ht.2⟩

theorem measurable (S : Set ℝ) (hs : MeasurableSet S) (N : ℕ) : MeasurableSet (J S N) :=
  hs.inter measurableSet_Ici

theorem eventually_mem (S : Set ℝ) (hp : S ⊆ Ioi 0) :
    ∀ t ∈ S, ∀ᶠ N in atTop, t ∈ J S N := by
  intro t ht
  have hlim : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact (hlim.eventually (gt_mem_nhds (show 0 < t from hp ht))).mono fun _ h ↦
    ⟨ht, le_of_lt h⟩

theorem cover (S : Set ℝ) (hs : MeasurableSet S) (hp : S ⊆ Ioi 0) :
    AECover (volume.restrict S) atTop (J S) where
  ae_eventually_mem := (ae_restrict_mem hs).mono (eventually_mem S hp)
  measurableSet := measurable S hs

/-- Every integrable density on a positive band has vanishing integral on the omitted part. -/
theorem tail (S : Set ℝ) (hs : MeasurableSet S) (hp : S ⊆ Ioi 0)
    (g : ℝ → ℝ) (hg : IntegrableOn g S) :
    Tendsto (fun N ↦ ∫ t in S \ J S N, g t) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N ↦ ∫ t in J S N, g t) atTop (𝓝 (∫ t in S, g t)) := by
    refine ((cover S hs hp).integral_tendsto_of_countably_generated (f := g) hg).congr' ?_
    exact Eventually.of_forall fun N ↦ by
      simp only [Measure.restrict_restrict_of_subset (J_subset S N)]
  have h := (tendsto_const_nhds (x := ∫ t in S, g t)).sub hlim
  rw [sub_self] at h
  exact h.congr' <| Eventually.of_forall fun N ↦
    (setIntegral_sdiff (measurable S hs N) hg (J_subset S N)).symm

#print axioms mono
#print axioms measurable
#print axioms eventually_mem
#print axioms cover
#print axioms tail

end Lemma10
end R26
end GoldbachBelowTwo.Hydra051.Independent
