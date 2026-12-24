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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace M17

/-- The parameter bound for the chosen bases is equivalent to the gap on all cusp values. -/
theorem ks (D : Original.Bases) :
    (∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) ↔
      ∀ (q : ℕ) [NeZero q] («λ'» : ℝ), «λ'» ∈ Review207.Scalar216.CuspValues q →
        (975 : ℝ) / 4096 ≤ «λ'» := by
  refine (R10.G20.gap_iff_abs_im D).symm.trans ?_
  constructor
  · intro h q _ «λ'» hx
    obtain ⟨i, rfl⟩ := realized_at ((D.atQ q).S.base (D.atQ q).H) hx
    change (975 : ℝ) / 4096 ≤ (D.atQ q).S.F.ev i
    rw [(R10.G20.same_rows D q).1]
    exact h q i
  · intro h q _ i
    rw [← (R10.G20.same_rows D q).1]
    have b := (D.atQ q).S.base (D.atQ q).H
    exact h q _ ⟨b.pos i, _, _, b.cusp i, b.nz i, (spec_sq _).symm⟩

#print axioms ks

end M17
end R16
end GoldbachBelowTwo.Hydra051.Independent
