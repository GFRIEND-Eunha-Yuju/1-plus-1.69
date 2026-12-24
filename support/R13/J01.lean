import Review12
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace J01

/-! Affine coordinates for the upper triangular matrices in SL(2, ℝ). -/

/-- The positive scale of an upper triangular matrix. -/
def dil (g : SL2R) : ℝ := (ent g 1 1) ^ (-2 : ℤ)

/-- The translation term of an upper triangular matrix. -/
def shift (g : SL2R) : ℝ := ent g 0 1 / ent g 1 1

variable {g h : SL2R}

private theorem diag_mul (hg : ent g 1 0 = 0) : ent g 0 0 * ent g 1 1 = 1 := by
  have hd : ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two, ent] using g.property
  simpa only [hg, mul_zero, sub_zero] using hd

theorem lower_right_ne_zero (hg : ent g 1 0 = 0) : ent g 1 1 ≠ 0 := by
  intro e
  have hd := diag_mul hg
  rw [e, mul_zero] at hd
  exact zero_ne_one hd

theorem dil_pos (hg : ent g 1 0 = 0) : 0 < dil g := by
  rw [dil, zpow_neg, zpow_two]
  exact inv_pos.mpr (mul_self_pos.mpr (lower_right_ne_zero hg))

theorem dil_eq_div (hg : ent g 1 0 = 0) : dil g = ent g 0 0 / ent g 1 1 := by
  have ha : ent g 0 0 = (ent g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left (diag_mul hg)
  rw [dil, zpow_neg, zpow_two, mul_inv_rev, div_eq_mul_inv, ha]

theorem upper_mul (hg : ent g 1 0 = 0) (hh : ent h 1 0 = 0) : ent (g * h) 1 0 = 0 := by
  rw [lsEnt_mul, hg, hh, zero_mul, mul_zero, add_zero]

theorem upper_inv (hg : ent g 1 0 = 0) : ent g⁻¹ 1 0 = 0 := by
  rw [(lsEnt_inv g).2.2.1, hg, neg_zero]

theorem dil_mul (hg : ent g 1 0 = 0) (hh : ent h 1 0 = 0) :
    dil (g * h) = dil g * dil h := by
  rw [dil_eq_div (upper_mul hg hh), dil_eq_div hg, dil_eq_div hh, lsEnt_mul, lsEnt_mul,
    hg, hh, zero_mul, mul_zero, add_zero, zero_add, div_mul_div_comm]

theorem shift_mul (hg : ent g 1 0 = 0) (hh : ent h 1 0 = 0) :
    shift (g * h) = dil g * shift h + shift g := by
  rw [shift, lsEnt_mul, lsEnt_mul, hg, zero_mul, zero_add, dil_eq_div hg, shift, shift,
    div_mul_div_comm, add_div, mul_div_mul_right _ _ (lower_right_ne_zero hh)]

theorem dil_inv (hg : ent g 1 0 = 0) : dil g⁻¹ = (dil g)⁻¹ := by
  rw [dil_eq_div (upper_inv hg), dil_eq_div hg, (lsEnt_inv g).1, (lsEnt_inv g).2.2.2,
    inv_div]

theorem shift_inv (hg : ent g 1 0 = 0) : shift g⁻¹ = -(dil g)⁻¹ * shift g := by
  have e := shift_mul (upper_inv hg) hg
  rw [inv_mul_cancel, dil_inv hg, show shift 1 = 0 by simp [shift, ent]] at e
  rw [neg_mul, eq_neg_iff_add_eq_zero, add_comm]
  exact e.symm

/-- On the upper half-plane the action is the real affine map with these coordinates. -/
theorem coe_smul (hg : ent g 1 0 = 0) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = (dil g : ℂ) * (z : ℂ) + (shift g : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change ((ent g 0 0 : ℂ) * (z : ℂ) + (ent g 0 1 : ℂ)) /
    ((ent g 1 0 : ℂ) * (z : ℂ) + (ent g 1 1 : ℂ)) = _
  rw [hg, Complex.ofReal_zero, zero_mul, zero_add, dil_eq_div hg, shift, Complex.ofReal_div,
    Complex.ofReal_div, add_div, div_mul_eq_mul_div]

theorem re_smul (hg : ent g 1 0 = 0) (z : ℍ) :
    (g • z).re = dil g * z.re + shift g := by
  simpa using congrArg Complex.re (coe_smul hg z)

theorem im_smul (hg : ent g 1 0 = 0) (z : ℍ) : (g • z).im = dil g * z.im := by
  simpa using congrArg Complex.im (coe_smul hg z)

#print axioms lower_right_ne_zero
#print axioms dil_pos
#print axioms dil_eq_div
#print axioms upper_mul
#print axioms upper_inv
#print axioms dil_mul
#print axioms shift_mul
#print axioms dil_inv
#print axioms shift_inv
#print axioms coe_smul
#print axioms re_smul
#print axioms im_smul

end J01
end R13
end GoldbachBelowTwo.Hydra051.Independent
