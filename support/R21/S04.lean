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
namespace R21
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

namespace Cell04

/-- Nonzero packets confine the product to a fixed positive interval for all real heights. -/
theorem exists_mul_bounds_of_packet_ne_zero (g : ℝ → ℂ) (hg : FoldPairs.test g) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ u w : ℝ, R19.Heights19.packet g u w ≠ 0 →
      a ≤ u * w ∧ u * w ≤ b := by
  obtain ⟨d, hd, hmin⟩ := R20.R22.exists_pos_le_of_four_ne_zero g hg
  obtain ⟨B, hB⟩ := (R20.R08.hasCompactSupport_lifted g hg).isCompact.bddAbove_image
    continuous_fst.continuousOn
  have hmax (r ξ : ℝ) (hne : R19.Orbital19.four g r ξ ≠ 0) : r ≤ B := by
    by_contra hr
    apply hne
    have hz (v : ℝ) : R19.Orbital19.lifted g r v = 0 := by
      by_contra hv
      exact hr (hB ⟨(r, v), subset_tsupport _ hv, rfl⟩)
    simp [R19.Orbital19.four, Real.fourier_eq, hz]
  refine ⟨(d / 2) ^ 2, max ((d / 2) ^ 2) ((B / 2) ^ 2), by positivity, le_max_left _ _, ?_⟩
  intro u w hp
  unfold R19.Heights19.packet at hp
  have hf := (mul_ne_zero_iff.mp hp).2
  have hlo : d / 2 ≤ Real.sqrt (u * w) := by linarith only [hmin _ _ hf]
  have hhi : Real.sqrt (u * w) ≤ B / 2 := by linarith only [hmax _ _ hf]
  have hpos : 0 < Real.sqrt (u * w) := lt_of_lt_of_le (half_pos hd) hlo
  rw [← Real.sq_sqrt (Real.sqrt_pos.mp hpos).le]
  exact ⟨pow_le_pow_left₀ (half_pos hd).le hlo 2,
    (pow_le_pow_left₀ hpos.le hhi 2).trans (le_max_right _ _)⟩

#print axioms exists_mul_bounds_of_packet_ne_zero

end Cell04
end R21
end GoldbachBelowTwo.Hydra051.Independent
