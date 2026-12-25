import EKLimit051

/-! # Integration by parts in the order integral for K

Only the `u` derivative is taken.  A single Wronskian handles both integrations
by parts, including `t = 0`; no closed formula for the integral is used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open MeasureTheory Set Filter Topology GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.EKLimit

private def uK (x : ℝ) (a : ℂ) (u : ℝ) : ℂ :=
  (Real.exp (-x * Real.cosh u) : ℂ) * Complex.cosh (a * u)

private def uG (x : ℝ) (a : ℂ) (u : ℝ) : ℂ :=
  ((x ^ 2 * Real.sinh u ^ 2 - x * Real.cosh u : ℝ) : ℂ) *
    (Real.exp (-x * Real.cosh u) : ℂ) * Complex.cosh (a * u)

/-- `k' cosh(au) - k a sinh(au)` with the derivative of `k` written out. -/
private def uW (x : ℝ) (a : ℂ) (u : ℝ) : ℂ :=
  ((-x * Real.sinh u : ℝ) : ℂ) * (Real.exp (-x * Real.cosh u) : ℂ) * Complex.cosh (a * u) -
    a * ((Real.exp (-x * Real.cosh u) : ℂ) * Complex.sinh (a * u))

private theorem uW_zero (x : ℝ) (a : ℂ) : uW x a 0 = 0 := by simp [uW]

private theorem hasDerivAt_uW (x : ℝ) (a : ℂ) (u : ℝ) :
    HasDerivAt (uW x a) (uG x a u - a ^ 2 * uK x a u) u := by
  have hd := ((Real.hasDerivAt_sinh u).const_mul (-x)).ofReal_comp
  have hk := ((Real.hasDerivAt_cosh u).const_mul (-x)).exp.ofReal_comp
  have ha : HasDerivAt (fun z : ℂ ↦ a * z) a (u : ℂ) := by
    simpa only [mul_one] using (hasDerivAt_id' (u : ℂ)).const_mul a
  refine (((hd.mul hk).mul ha.ccosh.comp_ofReal).sub
    ((hk.mul ha.csinh.comp_ofReal).const_mul a)).congr_deriv ?_
  simp only [uG, uK, Pi.mul_apply, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_sub, Complex.ofReal_pow]
  ring

/-- Absorb both polynomial weights into half the exponential, with `s = x sinh u`
and `y = x cosh u`. -/
private theorem parts_moments {s y : ℝ} (hs : 0 ≤ s) (h : s ≤ y) :
    s * Real.exp (-y) ≤ 2 * Real.exp (-(y / 2)) ∧
    |s ^ 2 - y| * Real.exp (-y) ≤ 18 * Real.exp (-(y / 2)) := by
  have he := (Real.exp_pos (-y)).le
  have h₁ : y * Real.exp (-y) ≤ 2 * Real.exp (-(y / 2)) := by
    calc
      _ ≤ 2 * Real.exp (y / 2) * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (y / 2)]) he
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have h₂ : s ^ 2 * Real.exp (-y) ≤ 16 * Real.exp (-(y / 2)) := by
    calc
      _ ≤ (4 * Real.exp (y / 4)) ^ 2 * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs
          (by linarith [Real.add_one_le_exp (y / 4)]) 2) he
      _ = _ := by
        rw [mul_pow, sq (Real.exp _), mul_assoc, ← Real.exp_add, ← Real.exp_add]
        ring_nf
  refine ⟨(mul_le_mul_of_nonneg_right h he).trans h₁, ?_⟩
  have hb : |s ^ 2 - y| ≤ s ^ 2 + y := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg s]
  refine (mul_le_mul_of_nonneg_right hb he).trans ?_
  rw [add_mul]
  linarith

private theorem parts_trig (t u : ℝ) :
    ‖Complex.cosh (2 * Complex.I * t * u)‖ ≤ 1 ∧
    ‖Complex.sinh (2 * Complex.I * t * u)‖ ≤ 1 := by
  have e : 2 * Complex.I * t * u = ((2 * t * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨Real.abs_cos_le_one _, Real.abs_sin_le_one _⟩

private theorem parts_dom {x C : ℝ} (hx : 0 < x) {f : ℝ → ℂ} (hf : Continuous f)
    (hb : ∀ u : ℝ, 0 < u → ‖f u‖ ≤ C * Real.exp (-x * Real.cosh u)) :
    IntegrableOn f (Ioi 0) := by
  refine Integrable.mono' (Integrable.const_mul (inner_integrable hx) C)
    hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hb u hu

private theorem parts_int {x : ℝ} (hx : 0 < x) (t : ℝ) :
    IntegrableOn (uK x (2 * Complex.I * t)) (Ioi 0) ∧
    IntegrableOn (uG x (2 * Complex.I * t)) (Ioi 0) ∧
    IntegrableOn (uW x (2 * Complex.I * t)) (Ioi 0) := by
  have hm (u : ℝ) (hu : 0 < u) := parts_moments
    (mul_nonneg hx.le (Real.sinh_pos_iff.mpr hu).le)
    (mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh u).le hx.le)
  have he (u : ℝ) : -(x * Real.cosh u / 2) = -(x / 2) * Real.cosh u := by ring
  have hh : 0 < x / 2 := half_pos hx
  refine ⟨parts_dom (C := 1) hx (by unfold uK; fun_prop) ?_,
    parts_dom (C := 18) hh (by unfold uG; fun_prop) ?_, ?_⟩
  · intro u _
    rw [uK, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (parts_trig t u).1
  · intro u hu
    rw [uG, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_of_le_one_right (by positivity) (parts_trig t u).1).trans ?_
    simpa only [mul_pow, neg_mul, he] using (hm u hu).2
  · unfold uW
    refine Integrable.sub' (parts_dom (C := 2) hh (by fun_prop) ?_)
      (Integrable.const_mul (parts_dom (C := 1) hx (by fun_prop) ?_) _)
    · intro u hu
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, neg_mul, abs_neg,
        abs_of_pos (mul_pos hx (Real.sinh_pos_iff.mpr hu)), Complex.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_of_le_one_right (by positivity) (parts_trig t u).1).trans ?_
      simpa only [neg_mul, he] using (hm u hu).1
    · intro u _
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, one_mul]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (parts_trig t u).2

/-- Transfer the two `u` derivatives from the exponential to the order factor.
Both integrals are absolutely convergent.  No division by the order occurs. -/
theorem integral_parts {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (∫ u in Ioi (0 : ℝ), ((x ^ 2 * Real.sinh u ^ 2 - x * Real.cosh u : ℝ) : ℂ) *
      (Real.exp (-x * Real.cosh u) : ℂ) * Complex.cosh (2 * Complex.I * t * u)) =
    (2 * Complex.I * t) ^ 2 * ∫ u in Ioi (0 : ℝ),
      (Real.exp (-x * Real.cosh u) : ℂ) * Complex.cosh (2 * Complex.I * t * u) := by
  let a : ℂ := 2 * Complex.I * t
  obtain ⟨hk, hg, hw⟩ := parts_int hx t
  have ha := Integrable.const_mul hk (a ^ 2)
  have hd : IntegrableOn (fun u ↦ uG x a u - a ^ 2 * uK x a u) (Ioi 0) :=
    Integrable.sub' hg ha
  have htop : Tendsto (uW x a) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun u _ ↦ hasDerivAt_uW x a u) hd hw
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hasDerivAt_uW x a u) hd htop
  rw [integral_sub hg ha, integral_const_mul, uW_zero, sub_zero] at h
  exact sub_eq_zero.mp h

/-- The same identity with the project's `besselK` on the right. -/
theorem besselK_parts {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (∫ u in Ioi (0 : ℝ), ((x ^ 2 * Real.sinh u ^ 2 - x * Real.cosh u : ℝ) : ℂ) *
      (Real.exp (-x * Real.cosh u) : ℂ) * Complex.cosh (2 * Complex.I * t * u)) =
    (2 * Complex.I * t) ^ 2 * besselK (2 * Complex.I * t) x :=
  integral_parts hx t

#print axioms integral_parts
#print axioms besselK_parts

end GoldbachBelowTwo.Hydra051.EKLimit
