import Mathlib

/-!
# Hyperbolic radial coordinate on the upper half-plane

All differentials are over ℝ in the complex chart. The trace identity uses
the positive factor y² before the Euclidean trace. The spectral convention
for the weight-zero Laplacian adds a minus sign.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section

open scoped ContDiff UpperHalfPlane
open Filter Topology
namespace GoldbachBelowTwo.Hydra051.Independent.R6.C5

/-- The hyperbolic radial coordinate in the complex chart. -/
def A (w : ℍ) (z : ℂ) : ℝ :=
  ((z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2) / (2 * z.im * w.im)

variable (w : ℍ) {z : ℂ}

theorem A_eq_cosh_dist (hz : 0 < z.im) :
    A w z = Real.cosh (dist (UpperHalfPlane.ofComplex z) w) := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz, UpperHalfPlane.cosh_dist']
  rfl

/-- Local equality permits differentiating in the chart without any claim
about the extension of `ofComplex` outside the upper half-plane. -/
theorem A_eventuallyEq_cosh_dist (hz : 0 < z.im) :
    A w =ᶠ[𝓝 z] (fun u : ℂ => Real.cosh (dist (UpperHalfPlane.ofComplex u) w)) := by
  have h : ∀ᶠ u : ℂ in 𝓝 z, 0 < u.im :=
    Complex.continuous_im.continuousAt.tendsto.eventually (lt_mem_nhds hz)
  exact h.mono fun _ hu => A_eq_cosh_dist w hu

theorem one_le_A (hz : 0 < z.im) : 1 ≤ A w z := by
  rw [A_eq_cosh_dist w hz]
  exact Real.one_le_cosh _

theorem contDiffAt_A (hz : 0 < z.im) : ContDiffAt ℝ ∞ (A w) z := by
  have hr : ContDiffAt ℝ ∞ Complex.re z := Complex.reCLM.contDiff.contDiffAt
  have hi : ContDiffAt ℝ ∞ Complex.im z := Complex.imCLM.contDiff.contDiffAt
  have hw := w.im_pos
  unfold A
  exact ((((hr.sub contDiffAt_const).pow 2).add (hi.pow 2)).add contDiffAt_const).div
    ((contDiffAt_const.mul hi).mul contDiffAt_const) (by
      change 2 * z.im * w.im ≠ 0
      positivity)

theorem contDiffOn_A : ContDiffOn ℝ ∞ (A w) {u : ℂ | 0 < u.im} :=
  fun _ hu => (contDiffAt_A w hu).contDiffWithinAt

theorem fderiv_A_one (hz : 0 < z.im) :
    fderiv ℝ (A w) z 1 = (z.re - w.re) / (z.im * w.im) := by
  have hw := w.im_pos
  rw [← ((contDiffAt_A w hz).differentiableAt (by simp)).lineDeriv_eq_fderiv]
  apply HasLineDerivAt.lineDeriv
  unfold HasLineDerivAt A
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    Complex.one_re, Complex.one_im, smul_eq_mul, mul_zero, mul_one, add_zero]
  have h := (((((hasDerivAt_id' (0 : ℝ)).const_add z.re).sub_const w.re).pow 2).add_const
    (z.im ^ 2)).add_const (w.im ^ 2)
  convert h.div_const (2 * z.im * w.im) using 1
  norm_num
  field_simp

theorem fderiv_A_I (hz : 0 < z.im) :
    fderiv ℝ (A w) z Complex.I =
      (z.im ^ 2 - ((z.re - w.re) ^ 2 + w.im ^ 2)) / (2 * z.im ^ 2 * w.im) := by
  have hw := w.im_pos
  rw [← ((contDiffAt_A w hz).differentiableAt (by simp)).lineDeriv_eq_fderiv]
  apply HasLineDerivAt.lineDeriv
  unfold HasLineDerivAt A
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    Complex.I_re, Complex.I_im, smul_eq_mul, mul_zero, mul_one, add_zero]
  have hy := (hasDerivAt_id' (0 : ℝ)).const_add z.im
  have hN := ((hy.pow 2).const_add ((z.re - w.re) ^ 2)).add_const (w.im ^ 2)
  have hD := (hy.const_mul 2).mul_const w.im
  convert hN.fun_div hD (by
    simp only [add_zero]
    positivity) using 1
  norm_num
  field_simp
  ring

/-- Evaluate the derivative of the first differential on the fixed vector
before restricting to the line. This identifies the actual second Fréchet
differential, even at the centre of the radial chart. -/
private theorem second_line (hz : 0 < z.im) (v : ℂ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (A w) (z + t • v) v)
      ((iteratedFDeriv ℝ 2 (A w) z) ![v, v]) 0 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (A w)) z :=
    (contDiffAt_A w hz).fderiv_right (by norm_num)
  have h := (h1.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const v z)
  rw [iteratedFDeriv_two_apply]
  change HasLineDerivAt ℝ (fun u => fderiv ℝ (A w) u v)
    (fderiv ℝ (fderiv ℝ (A w)) z v v) z v
  simpa using h.hasLineDerivAt v

theorem iteratedFDeriv_A_one (hz : 0 < z.im) :
    (iteratedFDeriv ℝ 2 (A w) z) ![1, 1] = 1 / (z.im * w.im) := by
  apply (second_line w hz 1).unique
  refine HasDerivAt.congr_of_eventuallyEq
    (f := fun t : ℝ => (z.re + t - w.re) / (z.im * w.im)) ?_ ?_
  · exact (((hasDerivAt_id' (0 : ℝ)).const_add z.re).sub_const w.re).div_const _
  · filter_upwards with t
    rw [fderiv_A_one w (by simpa using hz)]
    simp

theorem iteratedFDeriv_A_I (hz : 0 < z.im) :
    (iteratedFDeriv ℝ 2 (A w) z) ![Complex.I, Complex.I] =
      ((z.re - w.re) ^ 2 + w.im ^ 2) / (z.im ^ 3 * w.im) := by
  have hw := w.im_pos
  apply (second_line w hz Complex.I).unique
  refine HasDerivAt.congr_of_eventuallyEq
    (f := fun t : ℝ => ((z.im + t) ^ 2 - ((z.re - w.re) ^ 2 + w.im ^ 2)) /
      (2 * (z.im + t) ^ 2 * w.im)) ?_ ?_
  · have hy := ((hasDerivAt_id' (0 : ℝ)).const_add z.im).pow 2
    have hN := hy.sub_const ((z.re - w.re) ^ 2 + w.im ^ 2)
    have hD := (hy.const_mul 2).mul_const w.im
    convert hN.fun_div hD (by
      simp only [Pi.pow_apply, add_zero]
      positivity) using 1
    norm_num
    field_simp
    ring
  · filter_upwards [lt_mem_nhds (neg_lt_zero.mpr hz)] with t ht
    have hpos : 0 < (z + t • Complex.I).im := by
      simp only [Complex.add_im, Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one]
      rw [add_comm]
      exact neg_lt_iff_pos_add.mp ht
    rw [fderiv_A_I w hpos]
    simp

/-- Squared hyperbolic gradient of the radial coordinate. -/
theorem grad_sq_A (hz : 0 < z.im) :
    z.im ^ 2 * ((fderiv ℝ (A w) z 1) ^ 2 + (fderiv ℝ (A w) z Complex.I) ^ 2) =
      A w z ^ 2 - 1 := by
  have hw := w.im_pos
  rw [fderiv_A_one w hz, fderiv_A_I w hz]
  unfold A
  field_simp
  ring

/-- Euclidean trace multiplied by y², before the spectral minus sign. -/
theorem hessian_trace_A (hz : 0 < z.im) :
    z.im ^ 2 * ((iteratedFDeriv ℝ 2 (A w) z) ![1, 1] +
      (iteratedFDeriv ℝ 2 (A w) z) ![Complex.I, Complex.I]) = 2 * A w z := by
  have hw := w.im_pos
  rw [iteratedFDeriv_A_one w hz, iteratedFDeriv_A_I w hz]
  unfold A
  field_simp
  ring

end GoldbachBelowTwo.Hydra051.Independent.R6.C5
