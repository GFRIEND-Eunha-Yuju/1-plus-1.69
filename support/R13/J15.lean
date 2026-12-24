import Review12
import I14
import H13
import H18
import J01
import Grid13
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

namespace J15

/-! Sign ambiguity of the affine coordinates and uniqueness on the positive branch. -/

theorem dil_neg (g : SL2R) : J01.dil (-g) = J01.dil g := by
  change (-ent g 1 1) ^ (-2 : ℤ) = (ent g 1 1) ^ (-2 : ℤ)
  simp only [zpow_neg, zpow_two, neg_mul_neg]

theorem shift_neg (g : SL2R) : J01.shift (-g) = J01.shift g := by
  exact neg_div_neg_eq (ent g 0 1) (ent g 1 1)

variable {g h : SL2R}

theorem shift_inv (hg : ent g 1 0 = 0) :
    J01.shift g⁻¹ = -J01.shift g / J01.dil g := by
  rw [J01.shift_inv hg, div_eq_mul_inv, neg_mul, neg_mul, mul_comm]

theorem lower_right_eq_inv (hg : ent g 1 0 = 0) : ent g 1 1 = (ent g 0 0)⁻¹ := by
  have hd : ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two, ent] using g.property
  rw [hg, mul_zero, sub_zero] at hd
  exact eq_inv_of_mul_eq_one_right hd

theorem dil_eq_sq (hg : ent g 1 0 = 0) : J01.dil g = (ent g 0 0) ^ 2 := by
  rw [J01.dil_eq_div hg, lower_right_eq_inv hg, div_inv_eq_mul, pow_two]

private theorem eq_of_top_left_shift (hg : ent g 1 0 = 0) (hh : ent h 1 0 = 0)
    (ha : ent g 0 0 = ent h 0 0) (hs : J01.shift g = J01.shift h) : g = h := by
  have hd : ent g 1 1 = ent h 1 1 := by
    rw [lower_right_eq_inv hg, lower_right_eq_inv hh, ha]
  rw [J01.shift, J01.shift, hd, div_left_inj₀ (J01.lower_right_ne_zero hh)] at hs
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change ent g i j = ent h i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hs
  · exact hg.trans hh.symm
  · exact hd

/-- Fixing the positive top-left entry removes the central sign ambiguity. -/
theorem eq_of_dil_shift (hg : ent g 1 0 = 0) (hh : ent h 1 0 = 0)
    (hgp : 0 < ent g 0 0) (hhp : 0 < ent h 0 0)
    (hd : J01.dil g = J01.dil h) (hs : J01.shift g = J01.shift h) : g = h := by
  rw [dil_eq_sq hg, dil_eq_sq hh, sq_eq_sq₀ hgp.le hhp.le] at hd
  exact eq_of_top_left_shift hg hh hd hs

/-- Without a sign convention the two coordinates determine exactly the pair ±g. -/
theorem dil_shift_eq_iff (hg : ent g 1 0 = 0) (hh : ent h 1 0 = 0) :
    (J01.dil g = J01.dil h ∧ J01.shift g = J01.shift h) ↔ g = h ∨ g = -h := by
  constructor
  · rintro ⟨hd, hs⟩
    rw [dil_eq_sq hg, dil_eq_sq hh, sq_eq_sq_iff_eq_or_eq_neg] at hd
    rcases hd with ha | ha
    · exact Or.inl (eq_of_top_left_shift hg hh ha hs)
    · have hn : ent (-h) 1 0 = 0 := by
        change -ent h 1 0 = 0
        rw [hh, neg_zero]
      exact Or.inr (eq_of_top_left_shift hg hn ha (hs.trans (shift_neg h).symm))
  · rintro (rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · exact ⟨dil_neg _, shift_neg _⟩

#print axioms dil_neg
#print axioms shift_neg
#print axioms shift_inv
#print axioms lower_right_eq_inv
#print axioms dil_eq_sq
#print axioms eq_of_top_left_shift
#print axioms eq_of_dil_shift
#print axioms dil_shift_eq_iff

end J15
end R13
end GoldbachBelowTwo.Hydra051.Independent
