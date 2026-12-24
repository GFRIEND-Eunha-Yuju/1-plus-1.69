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

namespace M09

variable {q h n : ℕ} [NeZero q] {H : HolData} {f g : ℝ → ℂ}

theorem reg_add (s : R7.Published.Sieve) (area : B2.AreaHol q H) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    TwoCusps.regular q H false b h n (f + g) =
      TwoCusps.regular q H false b h n f + TwoCusps.regular q H false b h n g := by
  cases b
  · simp only [TwoCusps.regular, TwoCusps.chart, Bool.false_eq_true, ↓reduceIte]
    have sf := (R14.K16.summable_I s area hf hh hn).hasSum
    have sg := (R14.K16.summable_I s area hg hh hn).hasSum
    refine HasSum.tsum_eq ((sf.add sg).congr_fun ?_)
    intro k
    simp only [R14.K16.block, B7.term151, B15.holo_add hf hg, mul_add, Finset.sum_add_distrib]
  · simp [TwoCusps.regular]

theorem reg_smul (s : R7.Published.Sieve) (area : B2.AreaHol q H) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) (a : ℂ) (hf : FoldPairs.test f) :
    TwoCusps.regular q H false b h n (a • f) =
      a * TwoCusps.regular q H false b h n f := by
  cases b
  · simp only [TwoCusps.regular, TwoCusps.chart, Bool.false_eq_true, ↓reduceIte]
    have sf := (R14.K16.summable_I s area hf hh hn).hasSum
    refine HasSum.tsum_eq ((sf.mul_left a).congr_fun ?_)
    intro k
    unfold R14.K16.block
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [B7.term151, B7.term151, B15.holo_smul, mul_left_comm _ a]
  · simp [TwoCusps.regular]

#print axioms reg_add
#print axioms reg_smul

end M09
end R16
end GoldbachBelowTwo.Hydra051.Independent
