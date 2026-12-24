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
namespace R22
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

namespace Piece07

/-- The sum of absolute values is square integrable using only the single-seed
diagonal unfolding and the uniform multiplicity on a positive height band. -/
theorem memLp_abs_periodization (q : ℕ) [NeZero q] (n : ℕ) (hn : 0 < n)
    (b : Bool) (F : ℝ → ℂ) (hf : FoldPairs.test F) (hu : Surface21.Unfold q n b) :
    MemLp (fun z => ∑' i, ‖Period21.term q n b F i z‖) 2 (areaAt q) := by
  let : Countable (Cosets (Period21.valid (q := q) b)) := Series21.countable_cosets _
  have hm : AEStronglyMeasurable (fun z => ∑' i, ‖Period21.term q n b F i z‖) (areaAt q) :=
    (Measurable.tsum fun i => (Series21.term_continuous hf n b i).norm.measurable).aestronglyMeasurable
  obtain ⟨a, d, ha, had, hband⟩ :
      ∃ a d : ℝ, 0 < a ∧ a ≤ d ∧ Function.support F ⊆ Icc a d := by
    by_cases h0 : (tsupport F).Nonempty
    · obtain ⟨a, ha⟩ := hf.2.1.exists_isLeast h0
      obtain ⟨d, hd⟩ := hf.2.1.exists_isGreatest h0
      exact ⟨a, d, hf.2.2 ha.1, hd.2 ha.1, fun _ h =>
        ⟨ha.2 (subset_tsupport F h), hd.2 (subset_tsupport F h)⟩⟩
    · exact ⟨1, 1, one_pos, le_rfl, fun u h => (h0 ⟨u, subset_tsupport F h⟩).elim⟩
  let M := Multiplicity21.count a d (1 / (2 * Real.pi * n))
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  refine ((hu F hf).1.const_mul M).mono_nonneg (hm.norm.pow 2)
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun z => ?_)
  obtain ⟨s, hs, hz⟩ := Period21.finite (q := q) hn b ha had one_pos
    (by simpa using hband : Function.support F ⊆ Icc (a * 1) (d * 1)) z
  have hsq := Cell26.norm_tsum_sq_le_of_multiplicity (M := M)
    (fun i => (‖Period21.term q n b F i z‖ : ℂ))
    ⟨s, hs, fun i hi => by simp [hz i hi]⟩
  simpa only [← Complex.ofReal_tsum, Complex.norm_real, norm_norm, Period21.diagonal] using hsq

#print axioms memLp_abs_periodization

end Piece07
end R22
end GoldbachBelowTwo.Hydra051.Independent
