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
namespace R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace N01

/-- Coordinates of the action away from the upper triangular subgroup. -/
theorem coords (g : SL2R) (z : ℍ) (hc : ent g 1 0 ≠ 0) :
    let a := ent g 0 0
    let c := ent g 1 0
    let d := ent g 1 1
    (g • z).re = a / c - (z.re + d / c) / (c ^ 2 * ((z.re + d / c) ^ 2 + z.im ^ 2)) ∧
    (g • z).im = z.im / (c ^ 2 * ((z.re + d / c) ^ 2 + z.im ^ 2)) := by
  intro a c d
  let b := ent g 0 1
  change c ≠ 0 at hc
  have hdet : a * d - b * c = 1 := ent_det g
  have hact : ((g • z : ℍ) : ℂ) = ((a : ℂ) * z + b) / ((c : ℂ) * z + d) :=
    UpperHalfPlane.coe_specialLinearGroup_apply g z
  have hD : (c * z.re + d) ^ 2 + (c * z.im) ^ 2 =
      c ^ 2 * ((z.re + d / c) ^ 2 + z.im ^ 2) := by
    rw [mul_add, ← mul_pow, ← mul_pow, mul_add, mul_div_cancel₀ _ hc]
  have hpos : 0 < (c * z.re + d) ^ 2 + (c * z.im) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hc z.im_pos.ne'))
  rw [← hD, ← UpperHalfPlane.coe_re (g • z), ← UpperHalfPlane.coe_im (g • z), hact,
    Complex.div_re, Complex.div_im, ← add_div, ← sub_div]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im, zero_mul, sub_zero, add_zero, ← sq]
  constructor
  · rw [eq_sub_iff_add_eq, ← add_div, div_eq_div_iff hpos.ne' hc, add_mul,
      add_mul z.re (d / c) c, div_mul_cancel₀ _ hc]
    linear_combination -(c * z.re + d) * hdet
  · congr 1
    linear_combination z.im * hdet

#print axioms coords

end N01
end R17
end GoldbachBelowTwo.Hydra051.Independent
