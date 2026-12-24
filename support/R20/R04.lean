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
namespace R20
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

namespace R04

/-- The sum and difference coordinates for the two factors of the kernel. -/
def sumSub : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (z.1 + z.2, z.1 - z.2)
  map_add' x y := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c x := by
    simp [mul_add, mul_sub]

/-- Applying the change of variables twice doubles both coordinates. -/
private theorem sumSub_comp : sumSub.comp sumSub = (2 : ℝ) • LinearMap.id := by
  apply LinearMap.ext
  intro z
  apply Prod.ext <;> simp [sumSub] <;> ring

/-- The absolute Jacobian of the sum and difference map. -/
theorem abs_det_sumSub : |sumSub.det| = 2 := by
  have h : sumSub.det ^ 2 = (2 : ℝ) ^ 2 := by
    rw [pow_two, ← LinearMap.det_comp, sumSub_comp, LinearMap.det_smul, LinearMap.det_id,
      Module.finrank_prod, Module.finrank_self, mul_one]
  simpa only [abs_of_pos (show (0 : ℝ) < 2 by norm_num)] using
    (sq_eq_sq_iff_abs_eq_abs _ _).mp h

private theorem det_sumSub_ne : sumSub.det ≠ 0 := by
  intro h
  have ha := abs_det_sumSub
  rw [h, abs_zero] at ha
  norm_num at ha

private theorem sumSub_embedding : MeasurableEmbedding sumSub := by
  apply Topology.IsClosedEmbedding.measurableEmbedding
  apply LinearMap.isClosedEmbedding_of_injective
  exact not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr det_sumSub_ne)

/-- The pushforward of product volume has constant density one half. -/
theorem map_sumSub_volume :
    Measure.map sumSub volume = ENNReal.ofReal ((2 : ℝ)⁻¹) • volume := by
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume det_sumSub_ne, abs_inv,
    abs_det_sumSub]

/-- Integrability is equivalent in the two coordinate systems. -/
theorem integrable_sumSub_iff (F : ℝ × ℝ → ℂ) :
    Integrable F ↔ Integrable (fun z : ℝ × ℝ ↦ F (z.1 + z.2, z.1 - z.2)) := by
  change Integrable F ↔ Integrable (F ∘ sumSub)
  rw [← sumSub_embedding.integrable_map_iff, map_sumSub_volume]
  exact (integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).symm

/-- Whole-space substitution, including the Bochner convention off the integrable case. -/
theorem integral_sumSub (F : ℝ × ℝ → ℂ) :
    (∫ z : ℝ × ℝ, F z) = 2 * ∫ z : ℝ × ℝ, F (z.1 + z.2, z.1 - z.2) := by
  change (∫ z, F z) = 2 * ∫ z, F (sumSub z)
  rw [← sumSub_embedding.integral_map, map_sumSub_volume, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  norm_num
  ring

#print axioms abs_det_sumSub
#print axioms map_sumSub_volume
#print axioms integrable_sumSub_iff
#print axioms integral_sumSub

end R04
end R20
end GoldbachBelowTwo.Hydra051.Independent
