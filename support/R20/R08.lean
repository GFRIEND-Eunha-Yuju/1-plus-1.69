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

namespace R08

variable (g : ℝ → ℂ)

theorem contDiff_lifted (hg : FoldPairs.test g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => R19.Orbital19.lifted g z.1 z.2) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => Real.sqrt (1 + z.2 ^ 2)) := by
    fun_prop (disch := intros; positivity)
  exact (R17.N12.smooth_η.comp contDiff_snd).mul
    ((hg.1.comp (contDiff_fst.mul hs)).mul (Complex.ofRealCLM.contDiff.comp hs))

/-- The two support constraints persist under closure by continuity of the coordinate map. -/
theorem tsupport_lifted_subset :
    tsupport (fun z : ℝ × ℝ => R19.Orbital19.lifted g z.1 z.2) ⊆
      (fun z : ℝ × ℝ => (z.1 * Real.sqrt (1 + z.2 ^ 2), z.2)) ⁻¹'
        (tsupport g ×ˢ tsupport R17.N12.η) := by
  refine closure_minimal ?_ (((isClosed_tsupport g).prod (isClosed_tsupport R17.N12.η)).preimage
    (show Continuous (fun z : ℝ × ℝ => (z.1 * Real.sqrt (1 + z.2 ^ 2), z.2)) by fun_prop))
  intro z hz
  change R19.Orbital19.lifted g z.1 z.2 ≠ 0 at hz
  unfold R19.Orbital19.lifted at hz
  obtain ⟨hη, h⟩ := mul_ne_zero_iff.mp hz
  exact ⟨subset_tsupport g (mul_ne_zero_iff.mp h).1, subset_tsupport R17.N12.η hη⟩

/-- Divide by the strictly positive scale to enclose the support in a compact image. -/
theorem hasCompactSupport_lifted (hg : FoldPairs.test g) :
    HasCompactSupport (fun z : ℝ × ℝ => R19.Orbital19.lifted g z.1 z.2) := by
  have hi : Continuous (fun p : ℝ × ℝ => (p.1 / Real.sqrt (1 + p.2 ^ 2), p.2)) := by
    fun_prop (disch := intros; positivity)
  have hk := (hg.2.1.isCompact.prod R17.N12.compact_η.isCompact).image hi
  refine hk.of_isClosed_subset (isClosed_tsupport _) ?_
  intro z hz
  refine ⟨(z.1 * Real.sqrt (1 + z.2 ^ 2), z.2), tsupport_lifted_subset g hz, ?_⟩
  exact Prod.ext (mul_div_cancel_right₀ _ (by positivity)) rfl

theorem exists_pos_le_fst_tsupport_lifted (hg : FoldPairs.test g) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ tsupport (fun z : ℝ × ℝ => R19.Orbital19.lifted g z.1 z.2),
      a ≤ z.1 := by
  refine (hasCompactSupport_lifted g hg).isCompact.exists_forall_le'
    continuous_fst.continuousOn ?_
  intro z hz
  have hx : 0 < z.1 * Real.sqrt (1 + z.2 ^ 2) := hg.2.2 (tsupport_lifted_subset g hz).1
  exact pos_of_mul_pos_left hx (Real.sqrt_nonneg _)

#print axioms contDiff_lifted
#print axioms tsupport_lifted_subset
#print axioms hasCompactSupport_lifted
#print axioms exists_pos_le_fst_tsupport_lifted

end R08
end R20
end GoldbachBelowTwo.Hydra051.Independent
