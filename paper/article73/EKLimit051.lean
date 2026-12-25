import EKTest051
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # From the uncut K integral to the compact transforms in EKCut051

The Laplace integral below has no spectral multiplier.  The test absorbs `sinh b / 8`.
All cutoffs are on the x side; no uniform convergence in the spectral parameter is used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter Topology GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.EKLimit
open EKLaplace EKUnique FoldPairs

/-- The raw integrand against `dx`, not `dx/x`. -/
def raw (b : ℝ) (t : ℂ) (x : ℝ) : ℂ :=
  besselK (2 * Complex.I * t) x * (Real.exp (-x * Real.cosh b) : ℂ)

/-- The unscaled integral formula, including its separate central value. -/
def rawValue (b : ℝ) (t : ℂ) : ℂ :=
  if t = 0 then (b : ℂ) / Real.sinh b
  else Real.pi * Complex.sin (2 * t * b) /
    ((Real.sinh b : ℂ) * Complex.sinh (2 * (Real.pi * t)))

/-- Normalization is applied to the input of the actual `FoldPairs.negK`. -/
def cutTest (b : ℝ) (χ : ℝ → ℝ) (x : ℝ) : ℂ :=
  (Real.sinh b : ℂ) / 8 * x * (Real.exp (-x * Real.cosh b) : ℂ) * (χ x : ℂ)

/-- A smooth cutoff with compact support inside the positive ray gives an admissible test. -/
theorem cutTest_test (b : ℝ) {χ : ℝ → ℝ} (hd : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ioi 0) : test (cutTest b χ) := by
  have hsub : Function.support (cutTest b χ) ⊆ Function.support χ := by
    intro x hx he
    exact hx (by simp [cutTest, he])
  refine ⟨?_, hc.mono hsub, (closure_mono hsub).trans hs⟩
  have h : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have he : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.exp (-x * Real.cosh b)) := by fun_prop
  exact ((contDiff_const.mul h).mul (h.comp he)).mul (h.comp hd)

/-- The condition on the square restricts the strip to the two axes. -/
theorem strip_axes {t : ℂ} (ht : strip t) :
    (∃ u : ℝ, t = (u : ℂ)) ∨ (∃ θ : ℝ, 2 * |θ| < 1 ∧ t = θ * Complex.I) := by
  have he := ht.2
  rw [pow_two, Complex.mul_im, mul_comm t.im, ← two_mul] at he
  have hz : t.re * t.im = 0 := (mul_eq_zero.mp he).resolve_left (by norm_num)
  rcases mul_eq_zero.mp hz with hr | hi
  · exact Or.inr ⟨t.im, ht.1, by simpa only [hr, Complex.ofReal_zero, zero_add]
      using (Complex.re_add_im t).symm⟩
  · exact Or.inl ⟨t.re, by simpa only [hi, Complex.ofReal_zero, zero_mul, add_zero]
      using (Complex.re_add_im t).symm⟩

/-- The cancelled hyperbolic cosine cannot vanish in the open spectral cross. -/
theorem cosh_ne {t : ℂ} (ht : strip t) : Complex.cosh (Real.pi * t) ≠ 0 := by
  rcases strip_axes ht with ⟨u, rfl⟩ | ⟨θ, hθ, rfl⟩
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  · rw [← mul_assoc, ← Complex.ofReal_mul, Complex.cosh_mul_I, ← Complex.ofReal_cos]
    apply Complex.ofReal_ne_zero.mpr
    apply ne_of_gt
    apply Real.cos_pos_of_mem_Ioo
    have h : |Real.pi * θ| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_one_div Real.pi 2]
      exact (mul_lt_mul_of_pos_left (by linarith : |θ| < 1 / 2) Real.pi_pos)
    exact abs_lt.mp h

/-- Algebra of the raw formula. No division by the spectral parameter at zero. -/
theorem normalize {b : ℝ} {t : ℂ} (hb : 0 < b) (ht : strip t) :
    ((Real.sinh b : ℂ) * Complex.cosh (Real.pi * t)) * rawValue b t = S t b * wt t := by
  have hs := Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hb).ne'
  by_cases hz : t = 0
  · subst t
    simp [rawValue, wt, -Complex.ofReal_sinh]
    field_simp
  rw [rawValue, ite_eq_right hz, Complex.sinh_two_mul, S, ite_eq_right hz, wt, ite_eq_right hz]
  by_cases h : Complex.sinh (Real.pi * t) = 0
  · simp [h]
  have hc := cosh_ne ht
  field_simp

/-- Cancel `x` only on `Ioi 0`. This identity does not require the uncut formula. -/
theorem negK_cut (b : ℝ) (χ : ℝ → ℝ) (t : ℂ) :
    negK (cutTest b χ) t = ((Real.sinh b : ℂ) * Complex.cosh (Real.pi * t)) *
      ∫ x in Ioi (0 : ℝ), raw b t x * (χ x : ℂ) := by
  have he : (∫ x in Ioi (0 : ℝ), besselK (2 * Complex.I * t) x * cutTest b χ x / (x : ℂ)) =
      (Real.sinh b : ℂ) / 8 * ∫ x in Ioi (0 : ℝ), raw b t x * (χ x : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'
    unfold cutTest raw
    field_simp
  rw [negK, he]
  ring

/-- Pointwise domination by the norm of the original integrand. -/
theorem norm_cut_mul_le (z : ℂ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ‖z * (a : ℂ)‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_of_nonneg ha.1]
  exact mul_le_of_le_one_right (norm_nonneg _) ha.2

/-- Only measurability, the unit interval and eventual equality at each positive x
are needed at this step. In particular the cutoff index need not be monotone. -/
theorem tendsto_negK_cut {b : ℝ} {t : ℂ} (hb : 0 < b) (ht : strip t)
    (hi : IntegrableOn (raw b t) (Ioi 0))
    (hf : (∫ x in Ioi (0 : ℝ), raw b t x) = rawValue b t)
    {χ : ℕ → ℝ → ℝ} (hm : ∀ k, Measurable (χ k))
    (hu : ∀ k x, 0 < x → χ k x ∈ Icc (0 : ℝ) 1)
    (he : ∀ x, 0 < x → ∀ᶠ k in atTop, χ k x = 1) :
    Tendsto (fun k ↦ negK (cutTest b (χ k)) t) atTop (𝓝 (S t b * wt t)) := by
  have hl : Tendsto (fun k ↦ ∫ x in Ioi (0 : ℝ), raw b t x * (χ k x : ℂ)) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), raw b t x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖raw b t x‖)
      (fun k ↦ hi.aestronglyMeasurable.mul (hm k).complex_ofReal.aestronglyMeasurable)
      (Integrable.norm hi) ?_ ?_
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact norm_cut_mul_le _ (hu k x hx)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [he x hx] with k hk
      simp [hk]
  simp_rw [negK_cut]
  rw [hf] at hl
  rw [← normalize hb ht]
  exact hl.const_mul _

/-! ## Positivity on the imaginary axis and comparison on the real axis -/

/-- Real order gives a nonnegative real number, directly from the defining integral. -/
theorem ofReal_norm_besselK (r x : ℝ) : (‖besselK r x‖ : ℂ) = besselK r x := by
  unfold besselK
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, ← Complex.ofReal_mul,
    integral_complex_ofReal]
  rw [Complex.norm_of_nonneg (integral_nonneg fun u ↦
    mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)]

/-- The uncut integral has no cancellation on the imaginary axis. -/
theorem integral_norm_imag (b θ : ℝ) :
    (∫ x in Ioi (0 : ℝ), ‖raw b (θ * Complex.I) x‖) =
      ‖∫ x in Ioi (0 : ℝ), raw b (θ * Complex.I) x‖ := by
  have ho : 2 * Complex.I * (θ * Complex.I) = ((-2 * θ : ℝ) : ℂ) := by
    push_cast
    rw [show 2 * Complex.I * (θ * Complex.I) = 2 * θ * Complex.I ^ 2 by ring,
      Complex.I_sq]
    ring
  have h : ∀ x, (‖raw b (θ * Complex.I) x‖ : ℂ) = raw b (θ * Complex.I) x := by
    intro x
    rw [raw, ho, norm_mul, Complex.ofReal_mul, ofReal_norm_besselK,
      Complex.norm_of_nonneg (Real.exp_pos _).le]
  have e : (∫ x in Ioi (0 : ℝ), raw b (θ * Complex.I) x) =
      ((∫ x in Ioi (0 : ℝ), ‖raw b (θ * Complex.I) x‖ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (h x).symm)
  rw [e, Complex.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _)]

/-- For positive x the inner `K₀` integral is controlled by `exp (-x*u)`. -/
theorem inner_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u ↦ Real.exp (-x * Real.cosh u)) (Ioi (0 : ℝ)) := by
  refine Integrable.mono' (integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 0)
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left
    ((Real.self_le_sinh_iff.mpr (mem_Ioi.mp hu).le).trans (Real.sinh_lt_cosh _).le)
    (neg_nonpos.mpr hx.le)

/-- No assumption about a Bessel majorant: compare the defining cosine integral to `K₀`. -/
theorem norm_besselK_real (u : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖besselK (2 * Complex.I * u) x‖ ≤ ‖besselK 0 x‖ := by
  have he : besselK 0 x = ((∫ v in Ioi (0 : ℝ), Real.exp (-x * Real.cosh v) : ℝ) : ℂ) := by
    simp only [besselK, zero_mul, Complex.cosh_zero, mul_one, integral_complex_ofReal]
  rw [he, Complex.norm_of_nonneg (integral_nonneg fun v ↦ (Real.exp_pos _).le), besselK]
  refine norm_integral_le_of_norm_le (inner_integrable hx) (Eventually.of_forall fun v ↦ ?_)
  have ho : 2 * Complex.I * u * v = ((2 * u * v : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [ho, Complex.cosh_mul_I, ← Complex.ofReal_cos, norm_mul,
    Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- A real cutoff bounded by one cannot increase the integral beyond a positive
imaginary-axis comparison kernel. No sign is assumed for the real-frequency kernel. -/
theorem norm_negK_compare {b θ : ℝ} {t : ℂ} {χ : ℝ → ℝ}
    (hu : ∀ x, 0 < x → χ x ∈ Icc (0 : ℝ) 1)
    (hi : IntegrableOn (raw b (θ * Complex.I)) (Ioi 0))
    (hc : ∀ x, 0 < x → ‖raw b t x‖ ≤ ‖raw b (θ * Complex.I) x‖) :
    ‖negK (cutTest b χ) t‖ ≤ ‖(Real.sinh b : ℂ) * Complex.cosh (Real.pi * t)‖ *
      ‖∫ x in Ioi (0 : ℝ), raw b (θ * Complex.I) x‖ := by
  rw [negK_cut, norm_mul, ← integral_norm_imag]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (Integrable.norm hi) ?_)
    (norm_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (norm_cut_mul_le _ (hu x hx)).trans (hc x hx)

/-- Uniform for `|u| ≤ 1`, using the formula only at `t = 0`. -/
theorem norm_negK_real {b u : ℝ} (hb : 0 < b) (ht : |u| ≤ 1)
    {χ : ℝ → ℝ} (hu : ∀ x, 0 < x → χ x ∈ Icc (0 : ℝ) 1)
    (hi : IntegrableOn (raw b 0) (Ioi 0))
    (hf : (∫ x in Ioi (0 : ℝ), raw b 0 x) = rawValue b 0) :
    ‖negK (cutTest b χ) u‖ ≤ Real.cosh Real.pi * b := by
  have h : ‖negK (cutTest b χ) u‖ ≤ ‖(Real.sinh b : ℂ) * Complex.cosh (Real.pi * u)‖ *
      ‖∫ x in Ioi (0 : ℝ), raw b 0 x‖ := by
    have he : (0 : ℂ) = ((0 : ℝ) : ℂ) * Complex.I := by simp
    rw [he] at hi ⊢
    apply norm_negK_compare hu hi
    intro x hx
    simp only [raw, Complex.ofReal_zero, zero_mul, mul_zero, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_besselK_real u hx) (norm_nonneg _)
  have hs := Real.sinh_pos_iff.mpr hb
  have hcos : Real.cosh (Real.pi * u) ≤ Real.cosh Real.pi := by
    rw [Real.cosh_le_cosh, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  rw [hf, rawValue, ite_eq_left rfl, norm_div, norm_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_cosh, Complex.norm_of_nonneg hs.le, Complex.norm_of_nonneg hb.le,
    Complex.norm_of_nonneg (Real.cosh_pos _).le] at h
  refine h.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hcos hb.le))
  field_simp

/-- On the whole open imaginary segment, including either sign, the uncut
answer dominates each truncation. -/
theorem norm_negK_imag {b θ : ℝ} (hb : 0 < b) (ht : strip (θ * Complex.I))
    {χ : ℝ → ℝ} (hu : ∀ x, 0 < x → χ x ∈ Icc (0 : ℝ) 1)
    (hi : IntegrableOn (raw b (θ * Complex.I)) (Ioi 0))
    (hf : (∫ x in Ioi (0 : ℝ), raw b (θ * Complex.I) x) = rawValue b (θ * Complex.I)) :
    ‖negK (cutTest b χ) (θ * Complex.I)‖ ≤ Real.sinh b * ‖wt (θ * Complex.I)‖ := by
  have h := norm_negK_compare (t := θ * Complex.I) hu hi (fun _ _ ↦ le_rfl)
  rw [hf, ← norm_mul, normalize hb ht, norm_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (norm_S_le_sinh ht.1.le hb.le) (norm_nonneg _))

/-- Jordan's inequality, including the separately defined central weight. -/
theorem norm_wt_imag {θ : ℝ} (hθ : 2 * |θ| ≤ 1) : ‖wt (θ * Complex.I)‖ ≤ Real.pi / 2 := by
  by_cases hz : θ = 0
  · simp only [hz, Complex.ofReal_zero, zero_mul, wt, ite_true, norm_one]
    linarith [Real.two_le_pi]
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hz) Complex.I_ne_zero
  have hpi : |Real.pi * θ| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_one_div Real.pi 2]
    exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
  have hj := Real.mul_abs_le_abs_sin hpi
  have hpos : 0 < |Real.sin (Real.pi * θ)| :=
    lt_of_lt_of_le (mul_pos (by positivity)
      (abs_pos.mpr (mul_ne_zero Real.pi_pos.ne' hz))) hj
  rw [wt, ite_eq_right hn, ← mul_assoc, ← Complex.ofReal_mul, Complex.sinh_mul_I,
    ← Complex.ofReal_sin, mul_div_mul_right _ _ Complex.I_ne_zero, norm_div,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    div_le_iff₀ hpos]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hj Real.pi_div_two_pos.le)
  field_simp

/-- In particular, the segment bound is uniform right up to the two open endpoints. -/
theorem norm_negK_imag_abs {b θ : ℝ} (hb : 0 < b) (ht : strip (θ * Complex.I))
    {χ : ℝ → ℝ} (hu : ∀ x, 0 < x → χ x ∈ Icc (0 : ℝ) 1)
    (hi : IntegrableOn (raw b (θ * Complex.I)) (Ioi 0))
    (hf : (∫ x in Ioi (0 : ℝ), raw b (θ * Complex.I) x) = rawValue b (θ * Complex.I)) :
    ‖negK (cutTest b χ) (θ * Complex.I)‖ ≤ Real.sinh b * (Real.pi / 2) := by
  have hθ : 2 * |θ| < 1 := by simpa using ht.1
  exact (norm_negK_imag hb ht hu hi hf).trans
    (mul_le_mul_of_nonneg_left (norm_wt_imag hθ.le) (Real.sinh_pos_iff.mpr hb).le)

/-! ## Absolute Fubini for the raw K integral -/

/-- Joint integrand in `(x,u)` obtained by expanding the project's `besselK`. -/
def joint (b : ℝ) (t : ℂ) (p : ℝ × ℝ) : ℂ :=
  (Real.exp (-(Real.cosh p.2 + Real.cosh b) * p.1) : ℂ) *
    Complex.cosh (2 * Complex.I * t * p.2)

/-- Bound the order factor by a real exponential on the positive u-axis. -/
theorem norm_cosh_order_le (t : ℂ) {u : ℝ} (hu : 0 < u) :
    ‖Complex.cosh (2 * Complex.I * t * u)‖ ≤ Real.exp (2 * |t.im| * u) := by
  have he : |(2 * Complex.I * t * u).re| = 2 * |t.im| * u := by
    simp [Complex.mul_re, Complex.mul_im, abs_mul, abs_of_pos hu]
  generalize 2 * Complex.I * t * (u : ℂ) = z at he ⊢
  rw [← he, Complex.cosh, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, mul_two]
  exact add_le_add (Real.exp_le_exp.mpr (le_abs_self _))
    (Real.exp_le_exp.mpr (neg_le_abs _))

/-- Integrating the norm first in x gains `1 / (cosh u + cosh b)`. -/
theorem joint_norm_integral (b : ℝ) (t : ℂ) {u : ℝ} (hu : 0 < u) :
    (∫ x in Ioi (0 : ℝ), ‖joint b t (x, u)‖) ≤
      2 * Real.exp ((2 * |t.im| - 1) * u) := by
  have hd := add_pos (Real.cosh_pos u) (Real.cosh_pos b)
  simp only [joint, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos hd), mul_zero, Real.exp_zero,
    neg_div_neg_eq, one_div, ← div_eq_inv_mul, div_le_iff₀ hd]
  refine (norm_cosh_order_le t hu).trans ?_
  have he : Real.exp u ≤ 2 * (Real.cosh u + Real.cosh b) := by
    rw [Real.cosh_eq u]
    linarith [Real.exp_pos (-u), Real.cosh_pos b]
  calc
    _ = Real.exp ((2 * |t.im| - 1) * u) * Real.exp u := by
      rw [← Real.exp_add, sub_mul, one_mul, sub_add_cancel]
    _ ≤ _ := by
      rw [mul_assoc (2 : ℝ) (Real.exp _) _, mul_left_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le

/-- Absolute convergence on the whole vertical strip. No use of the closed form. -/
theorem joint_integrable (b : ℝ) {t : ℂ} (ht : 2 * |t.im| < 1) :
    Integrable (joint b t) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hm : Continuous (joint b t) := by unfold joint; fun_prop
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · refine Eventually.of_forall fun u ↦ ?_
    have hd := add_pos (Real.cosh_pos u) (Real.cosh_pos b)
    exact (Integrable.ofReal (𝕜 := ℂ)
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0)).mul_const
        (Complex.cosh (2 * Complex.I * t * (u : ℂ)))
  · refine Integrable.mono' (Integrable.const_mul
      (integrableOn_exp_mul_Ioi (sub_neg.mpr ht) 0) 2)
      hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact joint_norm_integral b t hu

/-- Undo the product of exponentials in `joint` inside the u integral. -/
theorem raw_eq_joint (b : ℝ) (t : ℂ) (x : ℝ) :
    raw b t x = ∫ u in Ioi (0 : ℝ), joint b t (x, u) := by
  rw [raw, besselK, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only [joint]
  rw [mul_right_comm _ (Complex.cosh _) _, ← Complex.ofReal_mul, ← Real.exp_add,
    show -x * Real.cosh u + -x * Real.cosh b = -(Real.cosh u + Real.cosh b) * x by ring]

/-- Thus even the raw integrability hypothesis of `tendsto_negK_cut` can be discharged. -/
theorem raw_integrable (b : ℝ) {t : ℂ} (ht : 2 * |t.im| < 1) :
    IntegrableOn (raw b t) (Ioi 0) := by
  rw [show raw b t = fun x ↦ ∫ u in Ioi (0 : ℝ), joint b t (x, u) from
    funext (raw_eq_joint b t)]
  exact (joint_integrable b ht).integral_prod_left

/-- Reduction to a single hyperbolic integral, before any residue computation. -/
theorem raw_integral_eq (b : ℝ) {t : ℂ} (ht : 2 * |t.im| < 1) :
    (∫ x in Ioi (0 : ℝ), raw b t x) = ∫ u in Ioi (0 : ℝ),
      Complex.cosh (2 * Complex.I * t * u) / ((Real.cosh u + Real.cosh b : ℝ) : ℂ) := by
  simp_rw [raw_eq_joint]
  rw [integral_integral_swap (f := fun x u ↦ joint b t (x, u)) (joint_integrable b ht)]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  have hd := add_pos (Real.cosh_pos u) (Real.cosh_pos b)
  dsimp only [joint]
  rw [integral_mul_const, integral_complex_ofReal, integral_exp_mul_Ioi (neg_neg_of_pos hd),
    mul_zero, Real.exp_zero, neg_div_neg_eq, one_div, Complex.ofReal_inv, div_eq_inv_mul]

/-! ## The central value and a segment bound without the uncut formula -/

/-- Evaluate the elementary hyperbolic integral at zero by a log primitive. -/
theorem integral_cosh_zero {b : ℝ} (hb : 0 < b) :
    (∫ u in Ioi (0 : ℝ), 1 / (Real.cosh u + Real.cosh b)) = b / Real.sinh b := by
  let G (a u : ℝ) := Real.log (1 + Real.exp a * Real.exp (-u))
  let F (u : ℝ) := (G (-b) u - G b u) / Real.sinh b
  have hs := Real.sinh_pos_iff.mpr hb
  have hd (a u : ℝ) : HasDerivAt (G a)
      (Real.exp a * (Real.exp (-u) * (-1)) / (1 + Real.exp a * Real.exp (-u))) u := by
    exact ((((hasDerivAt_id' u).neg.exp).const_mul (Real.exp a)).const_add 1).log
      (by dsimp; positivity)
  have hF (u : ℝ) : HasDerivAt F (1 / (Real.cosh u + Real.cosh b)) u := by
    have he := ((hd (-b) u).sub (hd b u)).div_const (Real.sinh b)
    have hp := add_pos (Real.cosh_pos u) (Real.cosh_pos b)
    convert he using 1
    field_simp
    rw [Real.sinh_eq, Real.cosh_eq u, Real.cosh_eq b, Real.exp_neg, Real.exp_neg]
    field_simp
    ring
  have hG (a : ℝ) : Tendsto (G a) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp a)).const_add 1
    simpa only [G, mul_zero, add_zero, Real.log_one] using h.log (by simp)
  have hl : Tendsto F atTop (𝓝 0) := by
    simpa only [F, sub_zero, zero_div] using ((hG (-b)).sub (hG b)).div_const (Real.sinh b)
  have h0 : G (-b) 0 - G b 0 = -b := by
    simp only [G, neg_zero, Real.exp_zero, mul_one]
    rw [← Real.log_div (by positivity) (by positivity),
      show (1 + Real.exp (-b)) / (1 + Real.exp b) = Real.exp (-b) by
        rw [Real.exp_neg]; field_simp; ring, Real.log_exp]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun u _ ↦ hF u)
    (fun u _ ↦ (div_pos zero_lt_one (add_pos (Real.cosh_pos u) (Real.cosh_pos b))).le) hl]
  dsimp only [F]
  rw [h0, zero_sub, neg_div, neg_neg]

/-- The `t = 0` formula is now an output, not an input or a limit of a quotient. -/
theorem raw_zero {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi (0 : ℝ), raw b 0 x) = rawValue b 0 := by
  rw [raw_integral_eq b (by simp), rawValue, ite_eq_left rfl]
  simp only [mul_zero, zero_mul, Complex.cosh_zero, ← Complex.ofReal_one,
    ← Complex.ofReal_div, integral_complex_ofReal, integral_cosh_zero hb]

/-- This L¹ bound is allowed to grow near the strip boundary. -/
theorem raw_norm_integral_le (b : ℝ) {t : ℂ} (ht : 2 * |t.im| < 1) :
    (∫ x in Ioi (0 : ℝ), ‖raw b t x‖) ≤ 2 / (1 - 2 * |t.im|) := by
  have hi := joint_integrable b ht
  have hn := sub_neg.mpr ht
  calc
    _ ≤ ∫ x in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), ‖joint b t (x, u)‖ := by
      apply integral_mono (Integrable.norm (raw_integrable b ht)) hi.integral_norm_prod_left
      intro x
      change ‖raw b t x‖ ≤ ∫ u in Ioi (0 : ℝ), ‖joint b t (x, u)‖
      rw [raw_eq_joint]
      exact norm_integral_le_integral_norm _
    _ = ∫ u in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), ‖joint b t (x, u)‖ :=
      integral_integral_swap (f := fun x u ↦ ‖joint b t (x, u)‖) hi.norm
    _ ≤ ∫ u in Ioi (0 : ℝ), 2 * Real.exp ((2 * |t.im| - 1) * u) := by
      refine integral_mono_ae hi.integral_norm_prod_right
        (Integrable.const_mul (integrableOn_exp_mul_Ioi hn 0) 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact joint_norm_integral b t hu
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi hn, mul_zero, Real.exp_zero,
        ← neg_sub 1 (2 * |t.im|), neg_div_neg_eq, ← mul_div_assoc, mul_one]

/-- Uniform on both imaginary half-segments even *without* a closed form. The
vanishing cosine cancels the possible growth in `raw_norm_integral_le`. -/
theorem norm_negK_imag_direct {b θ : ℝ} (hb : 0 < b) (hθ : 2 * |θ| < 1)
    {χ : ℝ → ℝ} (hu : ∀ x, 0 < x → χ x ∈ Icc (0 : ℝ) 1) :
    ‖negK (cutTest b χ) (θ * Complex.I)‖ ≤ Real.sinh b * Real.pi := by
  have ht : 2 * |((θ : ℂ) * Complex.I).im| < 1 := by simpa
  have hs := Real.sinh_pos_iff.mpr hb
  have hp := sub_pos.mpr hθ
  have hc : |Real.cos (Real.pi * θ)| ≤ Real.pi / 2 * (1 - 2 * |θ|) := by
    have he : Real.cos (Real.pi * θ) = Real.cos (Real.pi * |θ|) := by
      rcases le_total 0 θ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
    rw [he, ← Real.sin_pi_div_two_sub]
    refine Real.abs_sin_le_abs.trans ?_
    rw [show Real.pi / 2 - Real.pi * |θ| = Real.pi / 2 * (1 - 2 * |θ|) by ring,
      abs_of_pos (mul_pos Real.pi_div_two_pos hp)]
  have hi := raw_integrable b ht
  have h := norm_negK_compare (t := θ * Complex.I) hu hi (fun _ _ ↦ le_rfl)
  rw [← integral_norm_imag, norm_mul, Complex.norm_of_nonneg hs.le, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.cosh_mul_I, ← Complex.ofReal_cos, Complex.norm_real,
    Real.norm_eq_abs] at h
  have hraw : (∫ x in Ioi (0 : ℝ), ‖raw b (θ * Complex.I) x‖) ≤ 2 / (1 - 2 * |θ|) := by
    simpa using raw_norm_integral_le b ht
  refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hc hs.le) hraw
    (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
  field_simp

/-! ## Link the same concrete compact sequence on both spectral axes -/

/-- `EKTest.u` is zero-extended whereas `cutTest` need not be. Only positive x matters. -/
theorem negK_u_eq (b : ℝ) (k : ℕ) (t : ℂ) :
    negK (EKTest.u b k) t = negK (cutTest b (EKTest.cut k)) t := by
  rw [EKTest.negK_u, negK_cut]
  simp only [raw, Complex.ofReal_mul, mul_assoc]

/-- The concrete log-scale compact tests converge at every spectral point, given
only the value of the uncut integral at that point. -/
theorem tendsto_negK_u {b : ℝ} {t : ℂ} (hb : 0 < b) (ht : strip t)
    (hf : (∫ x in Ioi (0 : ℝ), raw b t x) = rawValue b t) :
    Tendsto (fun k ↦ negK (EKTest.u b k) t) atTop (𝓝 (S t b * wt t)) := by
  simp_rw [negK_u_eq]
  refine tendsto_negK_cut hb ht (raw_integrable b ht.1) hf ?_
    (fun k x _ ↦ EKTest.cut_mem k x) (fun x _ ↦ EKTest.cut_eventually_one x)
  intro k
  exact EKTest.χ_smooth.continuous.measurable.comp
    (Real.measurable_log.div_const ((k : ℝ) + 1))

/-- No uncut-formula hypothesis at the central spectral point. -/
theorem tendsto_negK_u_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (fun k ↦ negK (EKTest.u b k) 0) atTop (𝓝 (b : ℂ)) := by
  have h0 : strip 0 := by simp [strip]
  simpa only [S_zero, wt, ite_true, mul_one] using tendsto_negK_u hb h0 (raw_zero hb)

/-- The actual low real window has a bound independent of the cutoff and frequency. -/
theorem norm_negK_u_real {b : ℝ} (hb : 0 < b) (k : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    ‖negK (EKTest.u b k) u‖ ≤ Real.cosh Real.pi * b := by
  rw [negK_u_eq]
  exact norm_negK_real hb hu (fun x _ ↦ EKTest.cut_mem k x)
    (raw_integrable b (by simp)) (raw_zero hb)

/-- Uniform direct estimate up to both open imaginary endpoints, without a spectral gap. -/
theorem norm_negK_u_imag {b : ℝ} (hb : 0 < b) (k : ℕ) {θ : ℝ} (hθ : 2 * |θ| < 1) :
    ‖negK (EKTest.u b k) (θ * Complex.I)‖ ≤ Real.sinh b * Real.pi := by
  rw [negK_u_eq]
  exact norm_negK_imag_direct hb hθ (fun x _ ↦ EKTest.cut_mem k x)

/-- A common constant for both low windows in the exact scale of `EKUnique.major`. -/
def smallC (b : ℝ) : ℝ := max (8 * (Real.cosh Real.pi * b)) (Real.sinh b * Real.pi)

/-- No gap at zero, no closed subsegment restriction on the imaginary axis. -/
theorem norm_negK_u_small {b : ℝ} (hb : 0 < b)
    (k : ℕ) {t : ℂ} (ht : strip t) (hs : |t.re| ≤ 1) :
    ‖negK (EKTest.u b k) t‖ ≤ smallC b * major t := by
  have hm : 0 ≤ major t := by unfold major; positivity
  rcases strip_axes ht with ⟨u, rfl⟩ | ⟨θ, hθ, rfl⟩
  · have hp : (1 + |u|) ^ 3 ≤ (8 : ℝ) := by
      calc
        _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by
          rw [Complex.ofReal_re] at hs
          linarith) 3
        _ = 8 := by norm_num
    have hlow : (8 : ℝ)⁻¹ ≤ major u := by
      refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
      exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 8) (by positivity)).mpr hp
    calc
      _ ≤ Real.cosh Real.pi * b := norm_negK_u_real hb k hs
      _ = 8 * (Real.cosh Real.pi * b) * (8 : ℝ)⁻¹ := by ring
      _ ≤ 8 * (Real.cosh Real.pi * b) * major u := mul_le_mul_of_nonneg_left hlow
        (by have := Real.cosh_pos Real.pi; positivity)
      _ ≤ smallC b * major u := mul_le_mul_of_nonneg_right (le_max_left _ _) hm
  · have h1 : 1 ≤ major (θ * Complex.I) := by
      simp [major]
    have hc : 0 ≤ smallC b :=
      (mul_pos (Real.sinh_pos_iff.mpr hb) Real.pi_pos).le.trans (le_max_right _ _)
    exact (norm_negK_u_imag hb k hθ).trans
      ((le_max_right _ _).trans (le_mul_of_one_le_right hc h1))

/-- The only remaining bound here is a polynomial bound on the *large real* axis.
The noncentral uncut formula and this bound are independent inputs, not assertions of this file. -/
theorem approx_of_raw_and_tail
    (hf : ∀ b : ℝ, 0 < b → ∀ t : ℂ, strip t → t ≠ 0 →
      (∫ x in Ioi (0 : ℝ), raw b t x) = rawValue b t)
    (htail : ∀ b : ℝ, 0 < b → ∃ C : ℝ, ∀ k : ℕ, ∀ u : ℝ, 1 < |u| →
      ‖negK (EKTest.u b k) u‖ ≤ C * ((1 + |u|) ^ 3)⁻¹) :
    approx test negK := by
  intro b hb
  obtain ⟨C, hC⟩ := htail b hb
  have hF (t : ℂ) (ht : strip t) : (∫ x in Ioi (0 : ℝ), raw b t x) = rawValue b t := by
    by_cases h : t = 0
    · subst t; exact raw_zero hb
    · exact hf b hb t ht h
  refine ⟨EKTest.u b, max (smallC b) C, EKTest.test_u b, ?_,
    fun t ht ↦ tendsto_negK_u hb ht (hF t ht)⟩
  intro k t ht
  have hm : 0 ≤ major t := by unfold major; positivity
  rcases le_or_gt |t.re| 1 with hs | hl
  · exact (norm_negK_u_small hb k ht hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)
  have hmax : 0 ≤ max (smallC b) C :=
    ((mul_pos (Real.sinh_pos_iff.mpr hb) Real.pi_pos).le.trans (le_max_right _ _)).trans
      (le_max_left _ _)
  rcases strip_axes ht with ⟨u, rfl⟩ | ⟨θ, _, rfl⟩
  · exact (hC k u hl).trans (mul_le_mul (le_max_right _ _)
      (le_add_of_nonneg_left (norm_nonneg _)) (by positivity) hmax)
  · norm_num at hl

end GoldbachBelowTwo.Hydra051.EKLimit
