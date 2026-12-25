import AxisTransfer53
import Bessel200
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The radial integral of a nonzero Fourier mode. No continuation, K-division,
    or upper bound on the real part of the order is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
noncomputable section
open Complex MeasureTheory Set Filter Review200 GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.Radial60

lemma slice_int {ν : ℂ} (hν : 0 < ν.re) (x : ℝ) :
    Integrable (Review200.slice ν ν x) := by
  have h := ((log_mellin _ _ _).mp (decay_gamma hν)).1
  have hc : Continuous (Review200.slice ν ν x) := by
    unfold Review200.slice logTerm decay
    fun_prop
  refine h.norm.mono' hc.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Review200.slice, show (ν+ν)/2 = ν by ring, sub_self, zero_div, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  simp only [logTerm, zero_mul, Complex.exp_zero, one_mul, decay, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)

def bilateral (ν : ℂ) (a t : ℝ) :=
  (Real.exp (-(2*a) * Real.cosh t) : ℂ) * Complex.exp (ν*t)

theorem bilateral_K {ν : ℂ} (hν : 0 < ν.re) {a : ℝ} (ha : 0 < a) :
    Integrable (bilateral ν a) ∧
    (∫ t, bilateral ν a t) = 2 * besselK ν (2*a) := by
  let x := Real.log a
  have ex : Real.exp x = a := Real.exp_log ha
  have hi := slice_int hν x
  have he := Review200.slice_integral hi
  rw [← integral_add_left_eq_self _ x, logTerm, ex] at he
  have e : (fun t ↦ Review200.slice ν ν x (x+t)) =
      fun t ↦ Complex.exp (ν*x) * bilateral ν a t := by
    funext t
    rw [Review200.slice_eval, ex, bilateral]
  have h := hi.comp_add_left x
  rw [e] at h
  rw [e, integral_const_mul] at he
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero _)) _).mp h, ?_⟩
  apply mul_left_cancel₀ (Complex.exp_ne_zero (ν*x))
  rw [he]; ring

def heat (r y u : ℝ) : ℂ := (Real.exp (-(y^2*u) - r^2/u) : ℂ)

theorem heat_mellin {ν : ℂ} (hν : 0 < ν.re) {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    HasMellin (heat r y) ν (2 * ((r/y:ℝ):ℂ)^ν * besselK ν (2*(r*y))) := by
  obtain ⟨hi,he⟩ := bilateral_K hν (mul_pos hr hy)
  let d := Real.log (r/y)
  have ed : Real.exp d = r/y := Real.exp_log (div_pos hr hy)
  have ec : Complex.exp (ν*d) = ((r/y:ℝ):ℂ)^ν := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hr hy).ne'),
      ← Complex.ofReal_log (div_pos hr hy).le, mul_comm]
  have e : logTerm (heat r y) ν = fun t ↦ ((r/y:ℝ):ℂ)^ν * bilateral ν (r*y) (-d+t) := by
    funext t
    let w := -d+t
    have ew : Real.exp t = r/y * Real.exp w := by
      calc
        _ = Real.exp (d+w) := by rw [show d+w=t by dsimp [w]; ring]
        _ = _ := by rw [Real.exp_add, ed]
    have er : -(y^2*Real.exp t) - r^2/Real.exp t = -(2*(r*y))*Real.cosh w := by
      rw [ew, Real.cosh_eq, Real.exp_neg]
      field_simp
      ring
    have et : Complex.exp (ν*t) = ((r/y:ℝ):ℂ)^ν * Complex.exp (ν*w) := by
      rw [← ec, ← Complex.exp_add, show ν*(d:ℂ)+ν*(w:ℂ) = ν*(t:ℂ) by
        rw [← mul_add, ← Complex.ofReal_add, show d+w=t by dsimp [w]; ring]]
    rw [logTerm, heat, er, et, bilateral]
    dsimp only [w]; ring
  apply (log_mellin _ _ _).mpr
  rw [e]
  refine ⟨(hi.comp_add_left (-d)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add_left_eq_self, he]; ring

lemma sqrt_cpow {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x : ℂ) = (x:ℂ) ^ (1/2:ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.le]
  norm_num

lemma split_half {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x:ℂ)^s = (x:ℂ)^(s-1/2) * (Real.sqrt x:ℂ) := by
  rw [sqrt_cpow hx, ← Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), sub_add_cancel]

/-- The scalar has exactly the division by √m used in OrbitRead59.coefficient. -/
lemma scale_W {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (s : ℂ) :
    (k:ℂ)^s * (Real.sqrt Real.pi:ℂ) / Gamma s *
      (2 * ((Real.pi*m/k:ℝ):ℂ)^(s-1/2) * besselK (s-1/2) (2*(Real.pi*m*k))) =
    (Real.pi:ℂ)^s / Gamma s * (m:ℂ)^(s-1/2) / (Real.sqrt m:ℂ) * Axis53.W m k s := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have kn : ((k:ℝ):ℂ)^(s-1/2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hk'.ne'))
  have mn : (Real.sqrt m:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.2 hm').ne'
  rw [Axis53.W, ← Complex.ofReal_natCast k, ← Complex.ofReal_natCast m,
    Real.sqrt_mul hm'.le, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (mul_pos Real.pi_pos hm').le hk'.le,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le hm'.le,
    split_half hk' s, split_half Real.pi_pos s,
    show 2*(Real.pi*m*k) = 2*Real.pi*m*k by ring]
  generalize ((k:ℝ):ℂ)^(s-1/2) = z at kn ⊢
  field_simp [kn, mn]

def radial (m k : ℕ) (s : ℂ) (u : ℝ) :=
  (u:ℂ)^(s-1/2-1) * heat (Real.pi*m) k u

theorem radial_W {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {s : ℂ} (hs : 1/2 < s.re) :
    IntegrableOn (radial m k s) (Ioi 0) ∧
    (k:ℂ)^s * (Real.sqrt Real.pi:ℂ) / Gamma s * (∫ u in Ioi 0, radial m k s u) =
      (Real.pi:ℂ)^s / Gamma s * (m:ℂ)^(s-1/2) / (Real.sqrt m:ℂ) * Axis53.W m k s := by
  have hν : 0 < (s-1/2).re := by rw [sub_re, div_ofNat_re, one_re]; linarith
  have h := heat_mellin hν (mul_pos Real.pi_pos (Nat.cast_pos.mpr hm)) (Nat.cast_pos.mpr hk)
  exact ⟨h.1, (congrArg (fun z ↦ (k:ℂ)^s * (Real.sqrt Real.pi:ℂ) / Gamma s * z) h.2).trans
    (scale_W hm hk s)⟩

/-- Inner variable is the entire real horizontal line, outer variable positive. -/
def joint (m k : ℕ) (s : ℂ) (x u : ℝ) : ℂ :=
  ((u:ℂ)^(s-1) * Complex.exp (-(((k:ℝ)^2*u:ℝ):ℂ))) *
    (eAdd (-((m:ℤ):ℝ)*x) * Complex.exp (-(u:ℂ) * (x:ℂ)^2))

lemma gaussian (m k : ℕ) (s : ℂ) {u : ℝ} (hu : 0 < u) :
    (∫ x, joint m k s x u) = (Real.sqrt Real.pi:ℂ) * radial m k s u := by
  let t : ℂ := -(2*(Real.pi:ℂ)*m)
  have ep (x : ℝ) : eAdd (-((m:ℤ):ℝ)*x) = Complex.exp (Complex.I*t*x) := by
    unfold eAdd t
    push_cast
    congr 1; ring
  have h : -t^2/(4*(u:ℂ)) = -((((Real.pi*m)^2/u:ℝ)):ℂ) := by
    unfold t
    push_cast
    ring
  simp only [joint, ep]
  rw [integral_const_mul, fourierIntegral_gaussian (b:=(u:ℂ)) (by simpa using hu), h,
    Complex.div_cpow_ofReal_nonneg Real.pi_pos.le hu.le, ← sqrt_cpow Real.pi_pos,
    radial, heat, Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_neg, sub_eq_add_neg
      (-(((k:ℝ)^2*u:ℝ):ℂ)), Complex.exp_add,
    show s-1/2-1 = (s-1)-1/2 by ring, Complex.cpow_sub (s-1) (1/2) (ofReal_ne_zero.mpr hu.ne')]
  ring

theorem gaussian_W {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {s : ℂ} (hs : 1/2 < s.re) :
    IntegrableOn (fun u ↦ ∫ x, joint m k s x u) (Ioi 0) ∧
    (k:ℂ)^s / Gamma s * (∫ u in Ioi 0, ∫ x, joint m k s x u) =
      (Real.pi:ℂ)^s / Gamma s * (m:ℂ)^(s-1/2) / (Real.sqrt m:ℂ) * Axis53.W m k s := by
  obtain ⟨hi,he⟩ := radial_W hm hk hs
  have e : EqOn (fun u ↦ ∫ x, joint m k s x u)
      (fun u ↦ (Real.sqrt Real.pi:ℂ) * radial m k s u) (Ioi 0) := fun _ hu ↦ gaussian m k s hu
  refine ⟨(hi.const_mul (Real.sqrt Real.pi:ℂ)).congr ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦ (e hx).symm)), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, ← he]; ring

lemma norm_joint (m k : ℕ) (s : ℂ) (x : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖joint m k s x u‖ = u^(s.re-1) * Real.exp (-((k:ℝ)^2*u)) * Real.exp (-u*x^2) := by
  simp only [joint, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re,
    Complex.one_re, Kl.norm_eAdd, one_mul, Complex.norm_exp, Complex.neg_re,
    Complex.ofReal_re, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul]

theorem joint_int (m : ℕ) {k : ℕ} (hk : 0 < k) {s : ℂ} (hs : 1/2 < s.re) :
    Integrable (Function.uncurry (joint m k s)) (volume.prod (volume.restrict (Ioi 0))) := by
  have hm : Measurable (Function.uncurry (joint m k s)) := by
    unfold Function.uncurry joint eAdd
    fun_prop
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
    have hc : Continuous (fun x ↦ joint m k s x u) := by unfold joint eAdd; fun_prop
    refine ((integrable_exp_neg_mul_sq (show 0 < u from hu)).const_mul
      (u^(s.re-1) * Real.exp (-((k:ℝ)^2*u)))).mono' hc.aestronglyMeasurable ?_
    exact ae_of_all _ (fun x ↦ le_of_eq (norm_joint m k s x hu))
  · have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=s.re-1-1/2) (by linarith)
      (p:=1) one_pos (b:=(k:ℝ)^2) (by positivity)
    refine (hi.const_mul (Real.sqrt Real.pi)).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
    change 0 < u at hu
    simp only [Function.uncurry_apply_pair, norm_joint m k s _ hu, integral_const_mul,
      integral_gaussian, Real.sqrt_div Real.pi_pos.le, Real.rpow_one,
      Real.rpow_sub hu (s.re-1) (1/2), ← Real.sqrt_eq_rpow]
    ring

def line (m k : ℕ) (s : ℂ) (x : ℝ) : ℂ :=
  (((k:ℝ)/(x^2+(k:ℝ)^2):ℝ):ℂ)^s * eAdd (-((m:ℤ):ℝ)*x)

lemma laplace (m : ℕ) {k : ℕ} (hk : 0 < k) {s : ℂ} (hs : 1/2 < s.re) (x : ℝ) :
    line m k s x = (k:ℂ)^s / Gamma s * ∫ u in Ioi 0, joint m k s x u := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hp : 0 < x^2+(k:ℝ)^2 := by positivity
  have h0 : 0 < s.re := by linarith
  have e (u : ℝ) : joint m k s x u = eAdd (-((m:ℤ):ℝ)*x) *
      ((u:ℂ)^(s-1) * Complex.exp (-(((x^2+(k:ℝ)^2:ℝ):ℂ)*u))) := by
    have ex : -(((x^2+(k:ℝ)^2:ℝ):ℂ)*u) = -(((k:ℝ)^2*u:ℝ):ℂ) + -(u:ℂ)*(x:ℂ)^2 := by
      push_cast; ring
    rw [joint, ex, Complex.exp_add]; ring
  simp_rw [e]
  rw [integral_const_mul, Complex.integral_cpow_mul_exp_neg_mul_Ioi h0 hp, line,
    Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hk'.le hp.le,
    ← Complex.ofReal_one, Complex.div_cpow_ofReal_nonneg zero_le_one hp.le,
    Complex.ofReal_one, one_cpow, Complex.ofReal_natCast]
  field_simp [Complex.Gamma_ne_zero_of_re_pos h0]
  <;> ring

theorem line_W {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {s : ℂ} (hs : 1/2 < s.re) :
    Integrable (line m k s) ∧
    (∫ x, line m k s x) =
      (Real.pi:ℂ)^s / Gamma s * (m:ℂ)^(s-1/2) / (Real.sqrt m:ℂ) * Axis53.W m k s := by
  have hi := joint_int m hk hs
  rw [show line m k s = _ from funext (laplace m hk hs)]
  refine ⟨hi.integral_prod_left.const_mul _, ?_⟩
  rw [integral_const_mul, integral_integral_swap (f:=joint m k s) hi]
  exact (gaussian_W hm hk hs).2

#print axioms heat_mellin
#print axioms radial_W
#print axioms gaussian_W
#print axioms line_W
end GoldbachBelowTwo.Hydra051.Radial60
