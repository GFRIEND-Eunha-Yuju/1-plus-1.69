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

namespace Cell28

/-- Bounds on the bottom row from the heights of a point and its image. -/
theorem geometric_row_estimate {g : SL2R} {z : ℍ} {a b T : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hT : 0 < T)
    (hz : a * T ≤ z.im) (hz' : z.im ≤ b * T) (hg : a * T ≤ (g • z).im) :
    |ent g 1 0| ≤ Real.sqrt (b / a) / (a * T) ∧
    |ent g 1 0 * z.re + ent g 1 1| ≤ Real.sqrt (b / a) := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ g
  rw [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq,
    Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, abs_one, one_mul] at hg
  have hden : ‖UpperHalfPlane.denom G z‖ ≤ Real.sqrt (b / a) := by
    rw [Real.le_sqrt (norm_nonneg _) (div_nonneg (ha.le.trans hab) ha.le), Complex.sq_norm]
    apply (le_div_iff₀ ha).mpr
    apply (mul_le_mul_iff_left₀ hT).mp
    rw [mul_assoc, mul_comm _ (a * T)]
    exact ((le_div_iff₀ (UpperHalfPlane.normSq_denom_pos G z.im_ne_zero)).mp hg).trans hz'
  constructor
  · apply (le_div_iff₀ (mul_pos ha hT)).mpr
    refine (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans ?_
    rw [← abs_of_pos z.im_pos, ← abs_mul]
    have hi := (Complex.abs_im_le_norm (UpperHalfPlane.denom G z)).trans hden
    simp only [UpperHalfPlane.denom, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, UpperHalfPlane.coe_im, zero_mul, add_zero] at hi
    exact hi
  · have hr := (Complex.abs_re_le_norm (UpperHalfPlane.denom G z)).trans hden
    simp only [UpperHalfPlane.denom, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, UpperHalfPlane.coe_re, zero_mul, sub_zero] at hr
    exact hr

#print axioms geometric_row_estimate

end Cell28
end R21
end GoldbachBelowTwo.Hydra051.Independent
