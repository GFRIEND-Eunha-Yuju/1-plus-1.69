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

namespace I26
open scoped RealInnerProductSpace
variable {t x : ℝ} {V W : ℝ → ℂ}

/-- Squared mass of the full Green kernel against dx, with its factor 8 included. -/
theorem mass_K (ht : 16 < t) :
    IntegrableOn (fun y ↦ ‖Green75.K t y‖ ^ 2) (Ioi 0) ∧
    (∫ y in Ioi (0 : ℝ), ‖Green75.K t y‖ ^ 2) ≤ 90 := by
  simp only [Green75.K, norm_mul, Complex.norm_ofNat, ← Complex.ofReal_mul,
    ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨(EKLimit.besselK_norm_sq_integrable t).const_mul _, ?_⟩
  rw [integral_const_mul]
  have he := EKLimit.square_identity t
  have hpos := Real.cosh_pos (2 * (Real.pi * t))
  have ha : 3 ≤ Real.sinh (Real.pi * t) :=
    (Real.pi_gt_three.le.trans (le_mul_of_one_le_right Real.pi_pos.le (by linarith))).trans
      (Real.self_le_sinh_iff.mpr (by nlinarith [Real.pi_pos]))
  have hm : 16 * Real.cosh (Real.pi * t)^2 ≤ 9 * Real.cosh (2 * (Real.pi * t)) := by
    rw [Real.cosh_two_mul]
    nlinarith [Real.cosh_sq_sub_sinh_sq (Real.pi * t)]
  have hl := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ ∫ y in Ioi (0 : ℝ), ‖besselK (2 * Complex.I * t) y‖ ^ 2 from
      integral_nonneg fun _ ↦ sq_nonneg _)
  have hp : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  linarith only [hl, hp, (eq_div_iff hpos.ne').mp he]

/-- Cubic multiplier for the negative-sign Euler system. Its endpoint is 4t. -/
def flux (t : ℝ) (V W : ℝ → ℂ) (y : ℝ) : ℝ :=
  (4*t-y)^3 * (‖W y‖^2 + (4*t^2-y^2) * ‖V y‖^2) +
    3*y*(4*t-y)^2 * ⟪V y, W y⟫ +
    (3*y^2*(4*t-y) - 3/2*y*(4*t-y)^2) * ‖V y‖^2

def weight (t y : ℝ) : ℝ :=
  (24*t^2 + 8*t*y - 8*y^2) * (4*t-y)^2 +
    3/2*(4*t-y)^2 - 9*y*(4*t-y) + 3*y^2

/-- The cross term eliminates the squared derivative from the flux derivative. -/
theorem flux_deriv (hx : 0 < x) (h : R75.Equation (-1) t x V W) :
    HasDerivAt (flux t V W) (-(weight t x * ‖V x‖^2)) x := by
  have ha : W x / (x : ℂ) = x⁻¹ • W x := by
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  have hb : -(R75.pole (-1) t x : ℂ) * V x / (x : ℂ) =
      (-(4 * t ^ 2 - x ^ 2) / x) • V x := by
    rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_neg, R75.pole]
    push_cast
    ring
  have dv := h.1
  have dw := h.2
  rw [ha] at dv
  rw [hb] at dw
  have dy := hasDerivAt_id' x
  have dr := (hasDerivAt_const x (4*t)).sub dy
  have dq := (hasDerivAt_const x (4*t^2)).sub (dy.pow 2)
  have dA := (dr.pow 3).mul (dw.norm_sq.add (dq.mul dv.norm_sq))
  have dB := ((dy.const_mul 3).mul (dr.pow 2)).mul (dv.inner ℝ dw)
  have dC := ((((dy.pow 2).const_mul 3).mul dr).sub
    ((dy.const_mul (3/2 : ℝ)).mul (dr.pow 2))).mul dv.norm_sq
  convert (dA.add dB).add dC using 1
  · rfl
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm (W x) (V x)]
  unfold weight
  field_simp
  ring

/-- An upper bound suffices, even where the Euler potential changes sign. -/
theorem weight_le (ht : 16 < t) (hx : 0 ≤ x) (hu : x ≤ 4*t) :
    weight t x ≤ 417 * t^4 := by
  have ht0 : 0 < t := by linarith
  have hr : 0 ≤ 4*t-x := by linarith
  have hr2 : (4*t-x)^2 ≤ 16*t^2 := by nlinarith
  have hx2 : x^2 ≤ 16*t^2 := by nlinarith
  have hp : 24*t^2 + 8*t*x - 8*x^2 ≤ 26*t^2 := by nlinarith [sq_nonneg (t-2*x)]
  have h4 : 72*t^2 ≤ t^4 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 72 ≤ t^2 by nlinarith) (sq_nonneg t)]
  unfold weight
  linarith only [hr2, hx2, mul_nonneg hx hr, h4,
    mul_le_mul_of_nonneg_right hp (sq_nonneg (4*t-x)),
    mul_le_mul_of_nonneg_left hr2 (sq_nonneg t)]

theorem flux_lower (ht : 16 < t) (hx : 0 < x) (hu : x ≤ t/2) :
    150 * t^5 * ‖V x‖^2 ≤ flux t V W x := by
  let r := 4*t-x
  have ht0 : 0 < t := by linarith
  have hr : 7/2*t ≤ r := by unfold r; linarith
  have hr0 : 0 ≤ r := by linarith
  have hr2 : 49/4*t^2 ≤ r^2 := by nlinarith
  have hq : 15/4*t^2 ≤ 4*t^2-x^2 := by nlinarith
  have hc : 43*t^4 ≤ r^2 * (4*t^2-x^2) + 3*x^2 - 3/2*x*r - (3/2*x)^2 := by
    have hxr : x*r ≤ 2*t^2 := by unfold r; nlinarith
    have h4 : 2*t^2 ≤ t^4 := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ t^2 by nlinarith) (sq_nonneg t)]
    linarith only [mul_le_mul hr2 hq (by positivity) (sq_nonneg r), hxr, h4, sq_nonneg x, sq_nonneg t]
  have hsq := sq_nonneg ‖(3/2*x : ℝ) • V x + r • W x‖
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right] at hsq
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
  have hc' := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖V x‖)
  have hs : 150*t^5 ≤ r*(43*t^4) := by
    linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ t^4 by positivity),
      show 0 ≤ t^5 by positivity]
  refine (mul_le_mul_of_nonneg_right hs (sq_nonneg ‖V x‖)).trans ?_
  unfold flux
  change r * (43*t^4) * ‖V x‖^2 ≤ r^3 * (‖W x‖^2 + (4*t^2-x^2) * ‖V x‖^2) +
    3*x*r^2 * ⟪V x, W x⟫ + (3*x^2*r - 3/2*x*r^2) * ‖V x‖^2
  linarith only [mul_le_mul_of_nonneg_left hc' hr0, mul_nonneg hr0 hsq]


/-- Integration to the triple zero of the multiplier costs only the global dx mass. -/
theorem flux_upper (ht : 16 < t) (hx : 0 < x) (hu : x ≤ t/2)
    (he : ∀ y, 0 < y → R75.Equation (-1) t y V W)
    (hi : IntegrableOn (fun y ↦ ‖V y‖ ^ 2) (Ioi 0)) :
    flux t V W x ≤ 417 * t^4 * ∫ y in Ioi (0 : ℝ), ‖V y‖ ^ 2 := by
  have hab : x ≤ 4*t := by linarith
  have hs : Ioc x (4*t) ⊆ Ioi (0 : ℝ) := fun _ hy ↦ hx.trans hy.1
  have hw : IntervalIntegrable (fun y ↦ weight t y * ‖V y‖^2) volume x (4*t) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro y hy
    have hv := (he y (hx.trans_le hy.1)).1.continuousAt
    unfold weight
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have hft : (∫ y in x..4*t, weight t y * ‖V y‖^2) =
      -flux t V W (4*t) - -flux t V W x := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ -flux t V W y) _ hw
    intro y hy
    rw [uIcc_of_le hab] at hy
    have hy0 := hx.trans_le hy.1
    have hd := (flux_deriv hy0 (he y hy0)).neg
    rw [neg_neg] at hd
    exact hd
  have hz : flux t V W (4*t) = 0 := by simp [flux]
  rw [intervalIntegral.integral_of_le hab, hz, neg_zero, zero_sub, neg_neg] at hft
  rw [← hft]
  have hsmall := hi.mono_set hs
  refine (setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hw)
    (hsmall.const_mul (417 * t^4)) measurableSet_Ioc ?_).trans ?_
  · intro y hy
    exact mul_le_mul_of_nonneg_right (weight_le ht (hx.trans hy.1).le hy.2) (sq_nonneg _)
  · rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact setIntegral_mono_set hi (Eventually.of_forall fun y ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hy ↦ hs hy)

/-- Uniform oscillatory-region bound on the opposite-sign kernel. -/
theorem norm_K (ht : 16 < t) (hx : 0 < x) (hu : x ≤ t/2) :
    ‖Green75.K t x‖ ≤ 16 / Real.sqrt t := by
  obtain ⟨W, he⟩ := KEquation75.equation t
  obtain ⟨hi, hm⟩ := mass_K ht
  have h := (flux_lower ht hx hu (V := Green75.K t) (W := W)).trans
    ((flux_upper ht hx hu he hi).trans
      (mul_le_mul_of_nonneg_left hm (by positivity)))
  have ht0 : 0 < t := by linarith
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [div_pow, Real.sq_sqrt ht0.le, le_div_iff₀ ht0]
  apply le_of_mul_le_mul_left _ (show 0 < t^4 by positivity)
  linarith only [h, show 0 < t^4 by positivity]

theorem strip_K (ht : 16 < t) (hx : 0 < x) (hu : x ≤ t/2) :
    R75.Strip t x ‖Green75.K t x‖ := by
  refine ⟨0, le_rfl, (norm_K ht hx hu).trans ?_, Or.inl rfl⟩
  simp only [div_eq_mul_inv]
  linarith [inv_pos.mpr (show 0 < t by linarith)]

theorem local_K (ht : 16 < t) : Green75.Local (-1) t (Green75.K t) := by
  obtain ⟨W, hW⟩ := KEquation75.equation t
  exact ⟨W, fun x hx hu ↦ ⟨hW x hx, strip_K ht hx hu⟩⟩

open BesselPort214.Ord.T17Paper (formula formula_zero extend_K)
variable {X Y : ℝ} {f : ℝ → ℂ}

theorem euler_K (hx : 0 < X) (hy : 0 < Y)
    (hf : BesselPort214.Ord.T17Paper.Test X Y f) (ht : 16 * max X 1 < t) :
    R75.EulerData X Y t ‖formula 0 true f t‖ := by
  rw [formula_zero]
  change R75.EulerData X Y t ‖checkK f t‖
  rw [← extend_K f, ← Green75.applyK]
  exact Green75.kernel_tail (.inr rfl) hx hy (hf.extend24 hx) ht
    (local_K (by linarith [le_max_right X (1 : ℝ)]))

/-- The opposite-sign tail, with the same cutoff and constant as I12. -/
theorem kernels_tail_true (hy : 0 < Y) (hxy : Y ≤ X)
    (hf : BesselPort214.Ord.T17Paper.Test X Y f) (ht : 16 * max X 1 < t) :
    ‖formula 0 true f t‖ ≤ 13000 * (X/Y)^2 * (1/t^(5/2:ℝ) + X/t^3) := by
  have hx := hy.trans_le hxy
  obtain ⟨K, a, b, c, hK, ha, hb, hc, hu⟩ := euler_K hx hy hf ht
  have ht16 : 16 ≤ t := by linarith [le_max_right X (1 : ℝ)]
  have ht0 : 0 < t := by linarith
  have hq : 1 ≤ X/Y := (one_le_div hy).mpr hxy
  have hk : ∀ y ∈ Icc X (8*X), K y ≤ 28 / Real.sqrt t := by
    intro y h
    exact R75.strip_bound ht16 (hx.le.trans h.1) (by linarith [h.2, le_max_left X (1 : ℝ)]) (hK y h)
  exact (hu _ (by positivity : 0 ≤ 28 / Real.sqrt t) hk).trans
    ((mul_le_mul_of_nonneg_left (R75.mass hq ha hb hc) (by positivity)).trans (R75.scale hx hy ht0))

#print axioms mass_K
#print axioms flux_deriv
#print axioms weight_le
#print axioms flux_lower
#print axioms flux_upper
#print axioms norm_K
#print axioms strip_K
#print axioms local_K
#print axioms euler_K
#print axioms kernels_tail_true

/-- Opposite-sign instance of the article's third kernel estimate. -/
theorem printed3_true : Audit235.Printed3 true := by
  refine ⟨1, 16, 13000, ?_⟩
  intro X Y hx hy e f hf t ht h
  exact kernels_tail_true hy (by linarith) hf h

#print axioms printed3_true
end I26
end R12
end GoldbachBelowTwo.Hydra051.Independent
