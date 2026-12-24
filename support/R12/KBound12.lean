import I12
import I13
import Forum11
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
namespace R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Bounds
open BesselPort214.Ord.T17Paper
theorem j : Audit235.Printed3 false := by
  refine ⟨1,16,13000,?_⟩
  intro X Y hx hy e f hf t ht h
  exact I12.kernels_tail_false hy (by linarith) hf h


theorem inv_checkK {X Y : ℝ} {g : ℝ → ℂ} (hX : 0 < X) (hg : Test24 X Y g) (t : ℝ) :
    ‖checkK g t‖ ≤ 8 * Real.cosh (Real.pi*t) * (X⁻¹ * Real.log 8) := by
  have h8 : X ≤ 8 * X := by linarith
  have hi : IntegrableOn (fun x : ℝ ↦ X⁻¹ * x⁻¹) (Icc X (8 * X)) := by
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun x hx ↦ (hX.trans_le hx.1).ne')
  rw [checkK, norm_mul, norm_mul, Complex.norm_ofNat, ← Complex.ofReal_mul,
    ← Complex.ofReal_cosh, Complex.norm_of_nonneg (Real.cosh_pos _).le]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (Real.cosh_pos _).le)
  have hs : Icc X (8 * X) ⊆ Ioi (0 : ℝ) := fun _ hx ↦ hX.trans_le hx.1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs (by
    intro x hx
    have hz : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx.2 (hg.2.2.1 h))
    simp [hz])]
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hx0 := hX.trans_le hx.1
    have hg1 : ‖g x‖ ≤ 1 := by simpa using hg.2.2.2 0 (by decide) x hx0
    have hb := I13.norm_besselK_real_split t hx0 (le_refl 0)
    rw [sub_zero,Real.exp_neg,Real.exp_log hx0,zero_add] at hb
    rw [norm_div, norm_mul, Complex.norm_of_nonneg hx0.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (norm_nonneg _) hg1).trans (hb.trans
        (by simpa only [one_div] using one_div_le_one_div_of_le hX hx.1)))
      (inv_nonneg.mpr hx0.le)
  · rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h8,
      integral_inv_of_pos hX (hX.trans_le h8), mul_div_cancel_right₀ _ hX.ne']

theorem k_local {X Y t T : ℝ} {f : ℝ → ℂ} (hy : 0 < Y) (hxy : Y ≤ X)
    (hf : BesselPort214.Ord.T17Paper.Test X Y f) (ht : 0 < t) (hT : t ≤ T) :
    ‖BesselPort214.Ord.T17Paper.formula 0 true f t‖ ≤
        16 * Real.cosh (Real.pi*T) * Real.log 8 * ((1+|Real.log Y|)/(1+Y)) := by
  have hx := hy.trans_le hxy
  have hc : Real.cosh (Real.pi*t) ≤ Real.cosh (Real.pi*T) := by
    rw [Real.cosh_le_cosh, abs_of_pos (mul_pos Real.pi_pos ht),
      abs_of_pos (mul_pos Real.pi_pos (ht.trans_le hT))]
    exact mul_le_mul_of_nonneg_left hT Real.pi_pos.le
  rw [formula_zero]
  change ‖checkK f t‖ ≤ _
  rw [← extend_K f]
  have hl : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  let B := 2 * ((1+|Real.log Y|)/(1+Y))
  have h : ‖checkK (BesselPort214.Ord.T17Paper.extend f) t‖ ≤
      8 * Real.cosh (Real.pi*t) * (B * Real.log 8) := by
    rcases le_total Y 1 with d | d
    · refine (I13.norm_checkK_real hx (hf.extend24 hx) t).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hl)
          (mul_nonneg (by norm_num) (Real.cosh_pos _).le))
      have hm : max (-Real.log X) 0 ≤ |Real.log Y| :=
        max_le ((neg_le_neg (Real.log_le_log hy hxy)).trans (neg_le_abs _)) (abs_nonneg _)
      refine (show 1 + max (-Real.log X) 0 ≤ 1 + |Real.log Y| by linarith).trans ?_
      unfold B
      rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · refine (inv_checkK hx (hf.extend24 hx) t).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hl)
          (mul_nonneg (by norm_num) (Real.cosh_pos _).le))
      unfold B
      rw [← mul_div_assoc,← one_div,div_le_div_iff₀ hx (by positivity)]
      nlinarith [mul_nonneg hx.le (abs_nonneg (Real.log Y))]
  refine h.trans ?_
  calc
    _ ≤ 8 * Real.cosh (Real.pi*T) * (B * Real.log 8) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (by unfold B; positivity)
    _ = _ := by unfold B; ring

#print axioms j
#print axioms inv_checkK
#print axioms k_local
end Bounds
end R12
end GoldbachBelowTwo.Hydra051.Independent
