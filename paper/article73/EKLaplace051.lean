import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod

/-! # EK.3: the one-sided Laplace transform, including the central atom

The strip formulation includes both spectral axes. The identity at `t = 0` is a
separate Gamma integral, not evaluation of a quotient with denominator zero.
The measure-theoretic step uses a positive reference measure and an integrable
complex density; there is no positivity assumption on that density.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace GoldbachBelowTwo.Hydra051.EKLaplace
open MeasureTheory Set Complex Filter Topology

/-- EK's sine kernel, with its removable value filled in. -/
def S (t : ℂ) (b : ℝ) : ℂ :=
  if t = 0 then b else sin (2 * t * b) / (2 * t)

@[simp] theorem S_zero (b : ℝ) : S 0 b = b := by simp [S]

@[simp] theorem S_neg (t : ℂ) (b : ℝ) : S (-t) b = S t b := by
  by_cases ht : t = 0
  · simp [ht]
  · simp [S, ht, mul_neg, neg_mul]

theorem S_real (u b : ℝ) : S u b =
    ((if u = 0 then b else Real.sin (2 * b * u) / (2 * u) : ℝ) : ℂ) := by
  by_cases hu : u = 0
  · simp [hu]
  · simp only [S, ofReal_eq_zero, ite_eq_right hu, ofReal_div, ofReal_sin, ofReal_mul, ofReal_ofNat]
    rw [show 2 * (u : ℂ) * b = 2 * b * u by ring]

theorem S_imag (θ b : ℝ) : S (θ * I) b =
    ((if θ = 0 then b else Real.sinh (2 * b * θ) / (2 * θ) : ℝ) : ℂ) := by
  by_cases hθ : θ = 0
  · simp [hθ]
  · have ht := mul_ne_zero (ofReal_ne_zero.mpr hθ) I_ne_zero
    rw [S, ite_eq_right ht, ite_eq_right hθ, ofReal_div, ofReal_sinh, ofReal_mul, ofReal_mul,
      ofReal_mul, ofReal_ofNat, show 2 * (θ * I) * (b : ℂ) = 2 * b * θ * I by ring,
      sin_mul_I, ← mul_assoc, mul_div_mul_right _ _ I_ne_zero]

/-- Zero frequency. This real integral is valid already for `p > 0`. -/
theorem laplace_zero {p : ℝ} (hp : 0 < p) :
    ∫ b : ℝ in Ioi 0, Real.exp (-(p * b)) * b = (p ^ 2)⁻¹ := by
  have hΓ : Real.Gamma 2 = 1 := by simp
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hp
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, hΓ, mul_one, one_div, inv_pow] at h
  simpa only [Real.rpow_one, mul_comm _ (Real.exp _)] using h

private theorem shifts {z : ℂ} {p : ℝ} (h : |z.re| < p) :
    (z - p).re < 0 ∧ (-z - p).re < 0 := by
  simp only [sub_re, neg_re, ofReal_re]
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  constructor <;> linarith

private theorem ne_of_re_neg {a : ℂ} (ha : a.re < 0) : a ≠ 0 := by
  rintro rfl
  simp at ha

/-- Nonzero complex hyperbolic frequency. Both exponential integrals converge
separately, since `|Re z| < p`. -/
theorem laplace_sinh_div {p : ℝ} {z : ℂ} (hz : z ≠ 0) (h : |z.re| < p) :
    ∫ b : ℝ in Ioi 0, (Real.exp (-(p * b)) : ℂ) * (sinh (z * b) / z) =
      ((p : ℂ) ^ 2 - z ^ 2)⁻¹ := by
  obtain ⟨ha, hd⟩ := shifts h
  have h₁ := ne_of_re_neg ha
  have h₂ := ne_of_re_neg hd
  have hfun : ∀ b : ℝ, (Real.exp (-(p * b)) : ℂ) * (sinh (z * b) / z) =
      (exp ((z - p) * b) - exp ((-z - p) * b)) / (2 * z) := by
    intro b
    rw [ofReal_exp, ofReal_neg, ofReal_mul, Complex.sinh,
      show (z - p) * (b : ℂ) = -(p * (b : ℂ)) + z * b by ring,
      show (-z - p) * (b : ℂ) = -(p * (b : ℂ)) + -(z * b) by ring,
      exp_add, exp_add]
    ring
  simp_rw [hfun]
  rw [integral_div, integral_sub (integrableOn_exp_mul_complex_Ioi ha 0)
    (integrableOn_exp_mul_complex_Ioi hd 0), integral_exp_mul_complex_Ioi ha,
    integral_exp_mul_complex_Ioi hd, ofReal_zero, mul_zero, mul_zero, exp_zero,
    show (p : ℂ) ^ 2 - z ^ 2 = (z - p) * (-z - p) by ring]
  field_simp
  ring

private theorem freq_re (t : ℂ) : |(2 * t * I).re| = 2 * |t.im| := by
  simp [mul_re, mul_im, abs_mul]

private theorem freq_sq (t : ℂ) : (2 * t * I) ^ 2 = -(4 * t ^ 2) := by
  rw [mul_pow, I_sq]; ring

/-- No pole on the entire open Laplace strip, including zero. -/
theorem denominator_ne_zero {p : ℝ} {t : ℂ} (h : 2 * |t.im| < p) :
    (p : ℂ) ^ 2 + 4 * t ^ 2 ≠ 0 := by
  obtain ⟨ha, hd⟩ := shifts (z := 2 * t * I) (p := p) (by rwa [freq_re])
  rw [← sub_neg_eq_add, ← freq_sq, sq_sub_sq, show (p : ℂ) + 2 * t * I = -(- (2 * t * I) - p) by ring,
    show (p : ℂ) - 2 * t * I = -(2 * t * I - p) by ring]
  exact mul_ne_zero (neg_ne_zero.mpr (ne_of_re_neg hd)) (neg_ne_zero.mpr (ne_of_re_neg ha))

/-- EK.3 on the full strip. No exclusion at the origin. -/
theorem laplace_S {p : ℝ} {t : ℂ} (h : 2 * |t.im| < p) :
    ∫ b : ℝ in Ioi 0, (Real.exp (-(p * b)) : ℂ) * S t b =
      ((p : ℂ) ^ 2 + 4 * t ^ 2)⁻¹ := by
  by_cases ht : t = 0
  · subst t
    have hp : 0 < p := by simpa using h
    simp only [S_zero, ← ofReal_mul, integral_complex_ofReal, laplace_zero hp,
      ofReal_inv, ofReal_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero]
  · have hz := mul_ne_zero (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) ht) I_ne_zero
    have hs : ∀ b : ℝ, S t b = sinh (2 * t * I * b) / (2 * t * I) := by
      intro b
      rw [S, ite_eq_right ht, mul_right_comm (2 * t) I, sinh_mul_I, mul_div_mul_right _ _ I_ne_zero]
    simp_rw [hs]
    rw [laplace_sinh_div hz (by rwa [freq_re]), freq_sq, sub_neg_eq_add]

/-- The evaluated integral is nonzero. Thus it cannot be Lean's fallback
value for the integral of a nonintegrable function. -/
theorem integrableOn_laplace_S {p : ℝ} {t : ℂ} (h : 2 * |t.im| < p) :
    IntegrableOn (fun b : ℝ => (Real.exp (-(p * b)) : ℂ) * S t b) (Ioi 0) := by
  by_contra hbad
  exact inv_ne_zero (denominator_ne_zero h) ((laplace_S h).symm.trans (integral_undef hbad))

/-- Real-frequency formula, including `u = 0`. -/
theorem laplace_real {p : ℝ} (hp : 0 < p) (u : ℝ) :
    ∫ b : ℝ in Ioi 0, Real.exp (-(p * b)) *
      (if u = 0 then b else Real.sin (2 * b * u) / (2 * u)) = (p ^ 2 + 4 * u ^ 2)⁻¹ := by
  have h := laplace_S (p := p) (t := u) (by simpa using hp)
  simp_rw [S_real, ← ofReal_mul, integral_complex_ofReal] at h
  apply ofReal_inj.mp
  rw [h, ofReal_inv, ofReal_add, ofReal_mul, ofReal_pow, ofReal_pow, ofReal_ofNat]

/-- Imaginary-frequency formula. In EK `|θ| < 1/2` and `p > 1` suffice. -/
theorem laplace_imag {p θ : ℝ} (hθ : 2 * |θ| < p) :
    ∫ b : ℝ in Ioi 0, Real.exp (-(p * b)) *
      (if θ = 0 then b else Real.sinh (2 * b * θ) / (2 * θ)) = (p ^ 2 - 4 * θ ^ 2)⁻¹ := by
  have h := laplace_S (p := p) (t := θ * I) (by simpa using hθ)
  simp_rw [S_imag, ← ofReal_mul, integral_complex_ofReal] at h
  apply ofReal_inj.mp
  rw [h, ofReal_inv, ofReal_sub, ofReal_mul, ofReal_pow, ofReal_pow, ofReal_ofNat,
    mul_pow, I_sq]
  congr 1
  ring

/-- Sharp majorant integral: the imaginary frequency `i/2` is admissible
for this integral even though it is not a point of the EK spectrum. -/
theorem laplace_sinh {p : ℝ} (hp : 1 < p) :
    ∫ b : ℝ in Ioi 0, Real.exp (-(p * b)) * Real.sinh b = (p ^ 2 - 1)⁻¹ := by
  have h := laplace_imag (p := p) (θ := 1 / 2) (by norm_num; exact hp)
  have e (b : ℝ) : 2 * b * (1 / 2) = b := by ring
  norm_num [e] at h
  exact h

theorem integrableOn_laplace_sinh {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun b : ℝ => Real.exp (-(p * b)) * Real.sinh b) (Ioi 0) := by
  by_contra hbad
  have hd : 0 < p ^ 2 - 1 := by nlinarith
  exact inv_ne_zero hd.ne' ((laplace_sinh hp).symm.trans (integral_undef hbad))

/-- Integral representation valid also at zero frequency. -/
theorem S_eq_integral_cos (t : ℂ) (b : ℝ) :
    S t b = ∫ x in (0 : ℝ)..b, cos (2 * t * x) := by
  by_cases ht : t = 0
  · simp [ht, intervalIntegral.integral_const, real_smul]
  · rw [S, ite_eq_right ht, integral_cos_mul_complex (mul_ne_zero two_ne_zero ht)]
    simp

private theorem norm_cos_le (z : ℂ) : ‖cos z‖ ≤ Real.cosh z.im := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat, Real.cosh_eq]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (by norm_num)
  rw [norm_exp, norm_exp]
  simp [add_comm]

/-- Uniform domination for Fubini. The entire closed strip is allowed. -/
theorem norm_S_le_sinh {t : ℂ} {b : ℝ} (ht : 2 * |t.im| ≤ 1) (hb : 0 ≤ b) :
    ‖S t b‖ ≤ Real.sinh b := by
  rw [S_eq_integral_cos]
  refine (intervalIntegral.norm_integral_le_integral_norm hb).trans ?_
  have hc : Continuous (fun x : ℝ => ‖cos (2 * t * x)‖) := by fun_prop
  have hi := Real.continuous_cosh.intervalIntegrable (μ := volume) 0 b
  calc
    _ ≤ ∫ x in (0 : ℝ)..b, Real.cosh x := by
      refine intervalIntegral.integral_mono_on hb (hc.intervalIntegrable _ _) hi ?_
      intro x _
      refine (norm_cos_le _).trans (Real.cosh_le_cosh.mpr ?_)
      simpa [mul_im, abs_mul] using mul_le_mul_of_nonneg_right ht (abs_nonneg x)
    _ = Real.sinh b := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sinh x) hi,
        Real.sinh_zero, sub_zero]

section Density

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {t f : α → ℂ}

/-- Joint measurability, without deleting the zero frequency. -/
theorem measurable_S {b : α → ℝ} (ht : Measurable t) (hb : Measurable b) :
    Measurable (fun x => S (t x) (b x)) := by
  unfold S
  exact Measurable.ite (measurableSet_eq_fun ht measurable_const) (measurable_ofReal.comp hb)
    ((measurable_sin.comp ((measurable_const.mul ht).mul (measurable_ofReal.comp hb))).div
      (measurable_const.mul ht))

/-- Each spectral integral in EK3 exists as a Bochner integral. -/
theorem integrable_S_mul (hf : Integrable f μ) (ht : Measurable t)
    (hE : ∀ᵐ x ∂μ, 2 * |(t x).im| ≤ 1) {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun x => S (t x) b * f x) μ :=
  hf.bdd_mul (measurable_S ht measurable_const).aestronglyMeasurable
    (hE.mono fun _ hx => norm_S_le_sinh hx hb)

/-- Absolute integrability on the product is a consequence, not a hypothesis.
Here `f` already includes the weight `w`; its phase may be arbitrary. -/
theorem integrable_pair [SFinite μ] (hf : Integrable f μ) (ht : Measurable t)
    (hE : ∀ᵐ x ∂μ, 2 * |(t x).im| ≤ 1) {p : ℝ} (hp : 1 < p) :
    Integrable (Function.uncurry (fun (b : ℝ) (x : α) =>
      (Real.exp (-(p * b)) : ℂ) * (S (t x) b * f x)))
      ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
  have hi : Integrable (fun b : ℝ => Real.exp (-(p * b)) * Real.sinh b)
      (volume.restrict (Ioi 0)) := integrableOn_laplace_sinh hp
  have hm : Measurable (fun a : ℝ × α => (Real.exp (-(p * a.1)) : ℂ)) := by fun_prop
  have hs := measurable_S (ht.comp (measurable_snd (α := ℝ))) measurable_fst
  refine (hi.mul_prod hf.norm).mono' (hm.aestronglyMeasurable.mul
    (hs.aestronglyMeasurable.mul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd))) ?_
  have hb : ∀ᵐ b ∂volume.restrict (Ioi (0 : ℝ)), 0 < b := ae_restrict_mem measurableSet_Ioi
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
    Measure.quasiMeasurePreserving_snd.ae hE] with a ha hx
  dsimp only [Function.uncurry]
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_S_le_sinh hx ha.le)
    (Real.exp_pos _).le) (norm_nonneg _)

private theorem laplace_integral_sfinite [SFinite μ] (hf : Integrable f μ) (ht : Measurable t)
    (hE : ∀ᵐ x ∂μ, 2 * |(t x).im| ≤ 1) {p : ℝ} (hp : 1 < p) :
    (∫ b : ℝ in Ioi 0, (Real.exp (-(p * b)) : ℂ) * ∫ x, S (t x) b * f x ∂μ) =
      ∫ x, ((p : ℂ) ^ 2 + 4 * t x ^ 2)⁻¹ * f x ∂μ := by
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (integrable_pair hf ht hE hp)]
  refine integral_congr_ae ?_
  filter_upwards [hE] with x hx
  simp_rw [← mul_assoc (Real.exp _ : ℂ), integral_mul_const, laplace_S (hx.trans_lt hp)]

/-- Even for an arbitrary reference measure, the nonzero locus of an
integrable density is contained in a σ-finite measurable set. -/
private theorem finite_support_cover (hf : Integrable f μ) :
    ∃ s : Set α, SigmaFinite (μ.restrict s) ∧ ∀ x ∉ s, f x = 0 := by
  let A (n : ℕ) := toMeasurable μ {x | 1 / (n + 1 : ℝ) < ‖f x‖}
  let s := ⋃ n, A n
  have hm (n) : MeasurableSet (A n) := measurableSet_toMeasurable _ _
  have hs : MeasurableSet s := MeasurableSet.iUnion hm
  refine ⟨s, ⟨⟨⟨fun n => A n ∪ sᶜ, fun _ => trivial, ?_, ?_⟩⟩⟩, ?_⟩
  · intro n
    rw [Measure.restrict_apply ((hm n).union hs.compl)]
    have hsub : (A n ∪ sᶜ) ∩ s ⊆ A n := by
      rintro x ⟨h, hx⟩
      exact h.resolve_right (not_not.mpr hx)
    refine (measure_mono hsub).trans_lt ?_
    unfold A
    rw [measure_toMeasurable]
    exact hf.measure_norm_gt_lt_top (by positivity)
  · rw [← iUnion_union, show (⋃ n, A n) = s from rfl, union_compl_self]
  · intro x hx
    by_contra h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr h)
    exact hx (mem_iUnion.mpr ⟨n, subset_toMeasurable μ _ hn⟩)

/-- Fubini in EK.3, with no finiteness or atomlessness restriction on `μ`. -/
theorem laplace_integral (hf : Integrable f μ) (ht : Measurable t)
    (hE : ∀ᵐ x ∂μ, 2 * |(t x).im| ≤ 1) {p : ℝ} (hp : 1 < p) :
    (∫ b : ℝ in Ioi 0, (Real.exp (-(p * b)) : ℂ) * ∫ x, S (t x) b * f x ∂μ) =
      ∫ x, ((p : ℂ) ^ 2 + 4 * t x ^ 2)⁻¹ * f x ∂μ := by
  obtain ⟨s, hσ, hs⟩ := finite_support_cover hf
  have restrict (g : α → ℂ) : (∫ x in s, g x * f x ∂μ) = ∫ x, g x * f x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hs x hx, mul_zero]
  have h := laplace_integral_sfinite (μ := μ.restrict s) hf.restrict ht (ae_restrict_of_ae hE) hp
  simp_rw [restrict] at h
  exact h

/-- From EK3 to the uncompactified resolvent tests. -/
theorem resolvent_zero (hf : Integrable f μ) (ht : Measurable t)
    (hE : ∀ᵐ x ∂μ, 2 * |(t x).im| ≤ 1)
    (hS : ∀ b : ℝ, 0 < b → (∫ x, S (t x) b * f x ∂μ) = 0) {p : ℝ} (hp : 1 < p) :
    (∫ x, ((p : ℂ) ^ 2 + 4 * t x ^ 2)⁻¹ * f x ∂μ) = 0 := by
  rw [← laplace_integral hf ht hE hp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
  simp [hS b hb]

/-- Continuity in the test parameter, locally dominated on the positive half-line. -/
theorem continuousAt_spectral (hf : Integrable f μ) (ht : Measurable t)
    (hE : ∀ᵐ x ∂μ, 2 * |(t x).im| ≤ 1) {b : ℝ} (hb : 0 < b) :
    ContinuousAt (fun c : ℝ => ∫ x, S (t x) c * f x ∂μ) b := by
  refine continuousAt_of_dominated (F := fun c x => S (t x) c * f x)
    (bound := fun x => Real.sinh (b + 1) * ‖f x‖) ?_ ?_ (hf.norm.const_mul _) ?_
  · exact Eventually.of_forall fun c =>
      (measurable_S ht measurable_const).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds hb (lt_add_one b)] with c hc
    filter_upwards [hE] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_S_le_sinh hx hc.1.le).trans
      (Real.sinh_le_sinh.mpr hc.2.le)) (norm_nonneg _)
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : t x = 0
    · simp only [hx, S_zero]; fun_prop
    · simp only [S, ite_eq_right hx]; fun_prop

/-- Positive rational EK3 tests already supply every positive real test. -/
theorem spectral_zero_of_rat (hf : Integrable f μ) (ht : Measurable t)
    (hE : ∀ᵐ x ∂μ, 2 * |(t x).im| ≤ 1)
    (hQ : ∀ q : ℚ, 0 < q → (∫ x, S (t x) q * f x ∂μ) = 0) :
    ∀ b : ℝ, 0 < b → (∫ x, S (t x) b * f x ∂μ) = 0 := by
  intro b hb
  by_contra h
  have hn := (continuousAt_spectral hf ht hE hb).eventually_ne h
  obtain ⟨q, hq, he⟩ := Rat.denseRange_cast.mem_nhds (inter_mem (Ioi_mem_nhds hb) hn)
  exact he (hQ q ((Rat.cast_pos (K := ℝ)).mp (mem_Ioi.mp hq)))

/-- The entire Laplace step with just the countably many EK3 inputs. -/
theorem resolvent_zero_of_rat (hf : Integrable f μ) (ht : Measurable t)
    (hE : ∀ᵐ x ∂μ, 2 * |(t x).im| ≤ 1)
    (hQ : ∀ q : ℚ, 0 < q → (∫ x, S (t x) q * f x ∂μ) = 0) {p : ℝ} (hp : 1 < p) :
    (∫ x, ((p : ℂ) ^ 2 + 4 * t x ^ 2)⁻¹ * f x ∂μ) = 0 :=
  resolvent_zero hf ht hE (spectral_zero_of_rat hf ht hE hQ) hp

/-- Uniform bound on the resolvent from the actual absolute Laplace majorant. -/
theorem norm_resolvent_le {p : ℝ} {u : ℂ} (hp : 1 < p) (hu : 2 * |u.im| ≤ 1) :
    ‖((p : ℂ) ^ 2 + 4 * u ^ 2)⁻¹‖ ≤ (p ^ 2 - 1)⁻¹ := by
  rw [← laplace_S (hu.trans_lt hp), ← laplace_sinh hp]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (Integrable.norm (integrableOn_laplace_S (hu.trans_lt hp))) (integrableOn_laplace_sinh hp) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (norm_S_le_sinh hu (le_of_lt hb)) (Real.exp_pos _).le

theorem integrable_resolvent (hf : Integrable f μ) (ht : Measurable t)
    (hE : ∀ᵐ x ∂μ, 2 * |(t x).im| ≤ 1) {p : ℝ} (hp : 1 < p) :
    Integrable (fun x => ((p : ℂ) ^ 2 + 4 * t x ^ 2)⁻¹ * f x) μ := by
  refine hf.bdd_mul (c := (p ^ 2 - 1)⁻¹) ?_ (hE.mono fun _ hx => norm_resolvent_le hp hx)
  exact (show Measurable (fun x => ((p : ℂ) ^ 2 + 4 * t x ^ 2)⁻¹) by fun_prop).aestronglyMeasurable

end Density

/-! ## Compact real parameter for the downstream resolvent tests -/

namespace Compact

/-- Real extension of the compact coordinate. On either axis `t²` is real. -/
def coord (t : ℂ) : ℝ := 1 / (2 + 4 * (t ^ 2).re)

theorem measurable_coord : Measurable coord := by unfold coord; fun_prop

theorem coord_real (u : ℝ) : coord u = 1 / (2 + 4 * u ^ 2) := by
  simp [coord, sq]

theorem coord_imag (θ : ℝ) : coord (θ * I) = 1 / (2 - 4 * θ ^ 2) := by
  simp [coord, sq, sub_eq_add_neg]

private theorem coord_denom {t : ℂ} (ht : 2 * |t.im| ≤ 1) : 1 ≤ 2 + 4 * (t ^ 2).re := by
  have h := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow, sq_abs] at h
  rw [sq, mul_re]
  nlinarith [sq_nonneg t.re]

theorem coord_mem {t : ℂ} (ht : 2 * |t.im| ≤ 1) : coord t ∈ Ioc (0 : ℝ) 1 := by
  have hd := coord_denom ht
  have hpos := zero_lt_one.trans_le hd
  exact ⟨one_div_pos.mpr hpos, (div_le_iff₀ hpos).mpr (by simpa using hd)⟩

/-- The coordinate must occur in the numerator as well. `z > -1` corresponds
exactly to `p = √(2 + z) > 1`. Only this real reparametrization needs two axes. -/
theorem resolvent_as_smul {t : ℂ} (ht : 2 * |t.im| ≤ 1) (ha : (t ^ 2).im = 0)
    {z : ℝ} (hz : -1 < z) (v : ℂ) :
    ((Real.sqrt (2 + z) : ℂ) ^ 2 + 4 * t ^ 2)⁻¹ * v =
      (1 / (1 + z * coord t)) • (coord t • v) := by
  have he : ((t ^ 2).re : ℂ) = t ^ 2 := by
    apply Complex.ext
    · rw [ofReal_re]
    · rw [ofReal_im, ha]
  have hd := coord_denom ht
  have hd₀ : 0 < 2 + 4 * (t ^ 2).re := by linarith
  have hz₀ : 0 < 2 + 4 * (t ^ 2).re + z := by linarith
  have hmain : (Real.sqrt (2 + z) : ℂ) ^ 2 + 4 * t ^ 2 =
      ((2 + 4 * (t ^ 2).re + z : ℝ) : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt (by linarith), ofReal_add, ofReal_add,
      ofReal_add, ofReal_mul, he, ofReal_ofNat, ofReal_ofNat]
    ring
  rw [hmain, smul_smul, real_smul, ← ofReal_inv]
  congr 1
  apply ofReal_inj.mpr
  unfold coord
  field_simp

section CompactTests

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {t f : α → ℂ}

theorem integrable_coord_smul (hf : Integrable f μ) (ht : Measurable t)
    (hE : ∀ᵐ x ∂μ, 2 * |(t x).im| ≤ 1) :
    Integrable (fun x => coord (t x) • f x) μ := by
  refine hf.bdd_smul 1 (measurable_coord.comp ht).aestronglyMeasurable ?_
  filter_upwards [hE] with x hx
  rw [Function.comp_apply, Real.norm_of_nonneg (coord_mem hx).1.le]
  exact (coord_mem hx).2

/-- Direct input to compact resolvent uniqueness, on the original space. Use
`X x := coord (t x)` and density `fun x => X x • f x`. No pushforward needed. -/
theorem compact_resolvent_zero (hf : Integrable f μ) (ht : Measurable t)
    (hE : ∀ᵐ x ∂μ, 2 * |(t x).im| ≤ 1)
    (ha : ∀ᵐ x ∂μ, (t x ^ 2).im = 0)
    (hS : ∀ b : ℝ, 0 < b → (∫ x, S (t x) b * f x ∂μ) = 0) {z : ℝ} (hz : -1 < z) :
    (∫ x, (1 / (1 + z * coord (t x))) • (coord (t x) • f x) ∂μ) = 0 := by
  have hp : 1 < Real.sqrt (2 + z) := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  refine Eq.trans (integral_congr_ae ?_) (resolvent_zero hf ht hE hS hp)
  filter_upwards [hE, ha] with x hx hax
  exact (resolvent_as_smul hx hax hz (f x)).symm

/-- Sequence version matching `EKUnique.moments`' test hypothesis. -/
theorem compact_tests_of_rat (hf : Integrable f μ) (ht : Measurable t)
    (hE : ∀ᵐ x ∂μ, 2 * |(t x).im| ≤ 1)
    (ha : ∀ᵐ x ∂μ, (t x ^ 2).im = 0)
    (hQ : ∀ q : ℚ, 0 < q → (∫ x, S (t x) q * f x ∂μ) = 0)
    {z : ℕ → ℝ} (hz : ∀ j, 0 < z j) :
    ∀ j, (∫ x, (1 / (1 + z j * coord (t x))) • (coord (t x) • f x) ∂μ) = 0 :=
  fun j => compact_resolvent_zero hf ht hE ha (spectral_zero_of_rat hf ht hE hQ)
    (neg_one_lt_zero.trans (hz j))

end CompactTests
end Compact
end GoldbachBelowTwo.Hydra051.EKLaplace
