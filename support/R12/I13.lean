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

namespace I13

/-- The tangent inequality for exp at log 2 bounds the tail of the real K integral. -/
theorem cosh_exp_tail {x : ℝ} (hx : 0 < x) (u : ℝ) :
    Real.exp (-x * Real.cosh u) ≤ Real.exp (-Real.log x) * Real.exp (-u) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h := Real.add_one_le_exp (u + Real.log x - Real.log 2)
  rw [Real.exp_sub, Real.exp_add, Real.exp_log hx, Real.exp_log h2] at h
  rw [← Real.exp_add, Real.exp_le_exp, Real.cosh_eq]
  linarith only [h, Real.log_le_sub_one_of_pos h2, mul_pos hx (Real.exp_pos (-u))]

/-- Split the real-order-parameter integral at any nonnegative height. -/
theorem norm_besselK_real_split (t : ℝ) {x L : ℝ} (hx : 0 < x) (hL : 0 ≤ L) :
    ‖besselK (2 * Complex.I * t) x‖ ≤ L + Real.exp (-Real.log x - L) := by
  refine (EKLimit.norm_besselK_real t hx).trans ?_
  have he : besselK 0 x = ((∫ u in Ioi (0 : ℝ), Real.exp (-x * Real.cosh u) : ℝ) : ℂ) := by
    simp only [besselK, zero_mul, Complex.cosh_zero, mul_one, integral_complex_ofReal]
  have hi := EKLimit.inner_integrable hx
  have hl := hi.mono_set (Ioi_subset_Ioi hL)
  rw [he, Complex.norm_of_nonneg (integral_nonneg fun u ↦ (Real.exp_pos _).le),
    ← intervalIntegral.integral_interval_add_Ioi hi hl]
  apply add_le_add
  · calc
      _ ≤ ∫ _u : ℝ in (0 : ℝ)..L, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on hL
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          intervalIntegrable_const (fun u _ ↦ ?_)
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le) (Real.cosh_pos u).le)
      _ = L := by simp
  · have hg := (integrableOn_exp_neg_Ioi L).integrable.const_mul (Real.exp (-Real.log x))
    refine (integral_mono hl.integrable hg (cosh_exp_tail hx)).trans_eq ?_
    rw [integral_const_mul, integral_exp_neg_Ioi, sub_eq_add_neg, Real.exp_add]

/-- Uniform in all real spectral parameters, including zero. -/
theorem norm_besselK_real_small (t : ℝ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ‖besselK (2 * Complex.I * t) x‖ ≤ 1 + |Real.log x| := by
  have hn := Real.log_nonpos hx.le hx1
  have h := norm_besselK_real_split t hx (neg_nonneg.mpr hn)
  rwa [sub_self, Real.exp_zero, add_comm, ← abs_of_nonpos hn] at h

/-- Uniform on the entire half-line above a positive lower cutoff. -/
theorem norm_besselK_real_above (t : ℝ) {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) :
    ‖besselK (2 * Complex.I * t) x‖ ≤ 1 + max (-Real.log a) 0 := by
  have h := norm_besselK_real_split t (ha.trans_le hax) (le_max_right (-Real.log a) 0)
  refine h.trans ?_
  rw [add_comm]
  exact add_le_add_left (Real.exp_le_one_iff.mpr (sub_nonpos.mpr
    ((neg_le_neg (Real.log_le_log ha hax)).trans (le_max_left _ _)))) _

/-- The T17 test is supported on [X, 8X], of logarithmic length log 8. -/
theorem norm_checkK_real {X Y : ℝ} {g : ℝ → ℂ} (hX : 0 < X) (hg : Test24 X Y g) (t : ℝ) :
    ‖checkK g t‖ ≤ 8 * Real.cosh (Real.pi * t) * ((1 + max (-Real.log X) 0) * Real.log 8) := by
  let A := 1 + max (-Real.log X) 0
  have h8 : X ≤ 8 * X := by linarith
  have hi : IntegrableOn (fun x : ℝ ↦ A * x⁻¹) (Icc X (8 * X)) := by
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
    rw [norm_div, norm_mul, Complex.norm_of_nonneg hx0.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (norm_nonneg _) hg1).trans (norm_besselK_real_above t hX hx.1))
      (inv_nonneg.mpr hx0.le)
  · rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h8,
      integral_inv_of_pos hX (hX.trans_le h8), mul_div_cancel_right₀ _ hX.ne']

/-- Explicit uniform log bound for the normalized T17 K transform when 0 < t ≤ 1. -/
theorem norm_checkK_small {X Y t : ℝ} {g : ℝ → ℂ} (hX : 0 < X) (hg : Test24 X Y g)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖checkK g t‖ ≤ 8 * Real.cosh Real.pi * Real.log 8 * (1 + |Real.log X|) := by
  have hc : Real.cosh (Real.pi * t) ≤ Real.cosh Real.pi := by
    rw [Real.cosh_le_cosh, abs_of_pos (mul_pos Real.pi_pos ht), abs_of_pos Real.pi_pos]
    exact mul_le_of_le_one_right Real.pi_pos.le ht1
  have hm : max (-Real.log X) 0 ≤ |Real.log X| :=
    max_le (neg_le_abs _) (abs_nonneg _)
  have hl : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  refine (norm_checkK_real hX hg t).trans ?_
  rw [← mul_assoc, mul_right_comm _ _ (Real.log 8)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num)) hl) (by linarith only [hm])
    (by positivity) (by positivity)

#print axioms cosh_exp_tail
#print axioms norm_besselK_real_split
#print axioms norm_besselK_real_small
#print axioms norm_besselK_real_above
#print axioms norm_checkK_real
#print axioms norm_checkK_small

end I13
end R12
end GoldbachBelowTwo.Hydra051.Independent
