import Cells17
import N08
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

namespace Piece25

private theorem normalized_rep {q : ℕ} {σ g : SL2R} (hg : InGamma0 q g)
    (hc : 0 < ent (g * σ) 1 0) :
    ∃ r : R17.Cells.Representatives q σ, ent (g * r.val⁻¹) 1 0 = 0 := by
  let n : ℤ := -⌊ent (g * σ) 0 0 / ent (g * σ) 1 0⌋
  obtain ⟨hm, he, _, hlo, hhi⟩ := R17.N08.normalize hg hc
  refine ⟨⟨R17.N08.leftShift n g, hm, he.symm ▸ hc, hlo, ?_⟩, ?_⟩
  · exact hhi.trans_eq he.symm
  · change ent (g * (R17.N08.leftShift n g)⁻¹) 1 0 = 0
    rw [R17.N08.leftShift, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul,
      (lsEnt_inv _).2.2.1]
    change -((0 : ℤ) : ℝ) = 0
    simp

/-- Choose the projective sign before reducing the top entry by an integral translation. -/
theorem positive_rep {q : ℕ} [NeZero q] {σ g : SL2R} (hg : InGamma0 q g)
    (hc : ent (g * σ) 1 0 ≠ 0) :
    ∃ r : R17.Cells.Representatives q σ, ent (g * r.val⁻¹) 1 0 = 0 := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hp : 0 < ent (-g * σ) 1 0 := by
      rw [neg_mul]
      exact neg_pos.mpr hneg
    obtain ⟨r, hr⟩ := normalized_rep (R13.J10.neg_mem hg) hp
    refine ⟨r, ?_⟩
    rw [neg_mul] at hr
    change -ent (g * r.val⁻¹) 1 0 = 0 at hr
    exact neg_eq_zero.mp hr
  · exact normalized_rep hg hpos

#print axioms positive_rep

end Piece25
end R22
end GoldbachBelowTwo.Hydra051.Independent
