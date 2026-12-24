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

namespace M05
open R11.H11

variable {q : ℕ} [NeZero q] {H H' : HolData}

/-- The same Petersson coordinates give the change of basis at every Fourier index. -/
private theorem col_change (a : B2.AreaHol q H) (a' : B2.AreaHol q H')
    (k : W) (m : ℕ) (i : Ix H k) :
    col H 1 k m i = ∑ j, holInner (areaAt q) k.val (H'.form k.val j) (H.form k.val i) *
      col H' 1 k m j := by
  let c := fun j ↦ holInner (areaAt q) k.val (H'.form k.val j) (H.form k.val i)
  have he (z : ℍ) : slashH 1 k.val (H.form k.val i) z =
      ∑ j, c j * H'.form k.val j z := by
    rw [R12.Hol.atI]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, holInner] using
      congrFun (R12.I23.expansion a' k ((a k).1 i)) z
  have hs := (charts (NeZero.pos q)).1
  have e : R12.I15.expansion (slashH 1 k.val (H.form k.val i))
      (fun r ↦ ∑ j, c j * P39.slashCoeff H' 1 k j r) := by
    intro z
    rw [he z]
    simpa only [P39.slashCoeff, R12.Hol.atI, Finset.sum_mul] using
      hasSum_sum (s := Finset.univ) (fun j _ ↦
        ((R12.I15.chart ((a' k).1 j) hs).2.smul (c j)) z)
  have ec : P39.slashCoeff H 1 k i m = ∑ j, c j * P39.slashCoeff H' 1 k j m :=
    e.coeff (R12.I15.chart ((a k).1 i) hs).1 m
  simp only [H11.col, ec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ (c j) _

/-- Expand opposite slots and exchange just the two finite basis sums. -/
theorem kernel (a : B2.AreaHol q H) (a' : B2.AreaHol q H') (k : W) (h n : ℕ) :
    H11.pairing (col H 1 k h) (col H 1 k n) =
      H11.pairing (col H' 1 k h) (col H' 1 k n) := by
  simp only [H11.pairing, col_change a a' k n, col_change a' a k h,
    map_sum, map_mul, R12.Hol.symm, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ac_rfl

theorem hol (q : ℕ) [NeZero q] (H H' : HolData) (a : B2.AreaHol q H)
    (a' : B2.AreaHol q H') (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f} (hf : FoldPairs.test f) :
    R13.TwoCusps.regular q H false b h n f = R13.TwoCusps.regular q H' false b h n f := by
  -- The common interface carries test regularity. Termwise equality needs no convergence.
  have _ := hf
  cases b
  · simp only [TwoCusps.regular, TwoCusps.chart, Bool.false_eq_true, ↓reduceIte]
    refine tsum_congr fun k ↦ ?_
    change K16.block H k f h n = K16.block H' k f h n
    rw [K16.block_eq_I H k f hh hn, K16.block_eq_I H' k f hh hn, kernel a a' k h n]
  · rfl

#print axioms kernel
#print axioms hol
end M05
end R16
end GoldbachBelowTwo.Hydra051.Independent
