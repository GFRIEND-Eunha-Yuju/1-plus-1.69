import Wave9
import Finish8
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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace F17

/-! Integration by parts for the closed strip `|ν.re| ≤ 1`.
The Wronskian and moment estimates follow EKParts051. -/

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

/-- Both order factors are bounded by the same real hyperbolic cosine. -/
theorem parts_trig {ν : ℂ} (hν : |ν.re| ≤ 1) (u : ℝ) :
    ‖Complex.cosh (ν * u)‖ ≤ Real.cosh u ∧
    ‖Complex.sinh (ν * u)‖ ≤ Real.cosh u := by
  have hr : |(ν * u).re| ≤ |u| := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg u) hν
  have hb : (‖Complex.exp (ν * u)‖ + ‖Complex.exp (-(ν * u))‖) / 2 ≤ Real.cosh u := by
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, ← Real.cosh_eq]
    exact Real.cosh_le_cosh.mpr hr
  constructor
  · rw [Complex.cosh, norm_div, Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans hb
  · rw [Complex.sinh, norm_div, Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans hb

/-- Absorb the extra factor from the strip estimate into half the decay. -/
theorem cosh_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u ↦ Real.exp (-x * Real.cosh u) * Real.cosh u) (Ioi (0 : ℝ)) := by
  refine Integrable.mono' (Integrable.const_mul (EKLimit.inner_integrable (half_pos hx)) (2 / x))
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with u
  have hm := (parts_moments (mul_pos hx (Real.cosh_pos u)).le le_rfl).1
  rw [Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).le,
    div_mul_eq_mul_div, le_div_iff₀ hx]
  calc
    _ = x * Real.cosh u * Real.exp (-(x * Real.cosh u)) := by rw [neg_mul]; ring
    _ ≤ 2 * Real.exp (-(x * Real.cosh u / 2)) := hm
    _ = _ := by rw [show -(x / 2) * Real.cosh u = -(x * Real.cosh u / 2) by ring]

private theorem parts_dom {x C : ℝ} (hx : 0 < x) {f : ℝ → ℂ} (hf : Continuous f)
    (hb : ∀ u : ℝ, 0 < u → ‖f u‖ ≤ C * Real.exp (-x * Real.cosh u) * Real.cosh u) :
    IntegrableOn f (Ioi 0) := by
  refine Integrable.mono' (Integrable.const_mul (cosh_integrable hx) C)
    hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [← mul_assoc]
  exact hb u hu

private theorem parts_int {x : ℝ} (hx : 0 < x) {ν : ℂ} (hν : |ν.re| ≤ 1) :
    IntegrableOn (uK x ν) (Ioi 0) ∧
    IntegrableOn (uG x ν) (Ioi 0) ∧
    IntegrableOn (uW x ν) (Ioi 0) := by
  have hm (u : ℝ) (hu : 0 < u) := parts_moments
    (mul_nonneg hx.le (Real.sinh_pos_iff.mpr hu).le)
    (mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh u).le hx.le)
  have he (u : ℝ) : -(x * Real.cosh u / 2) = -(x / 2) * Real.cosh u := by ring
  have hh : 0 < x / 2 := half_pos hx
  refine ⟨parts_dom (C := 1) hx (by unfold uK; fun_prop) ?_,
    parts_dom (C := 18) hh (by unfold uG; fun_prop) ?_, ?_⟩
  · intro u _
    rw [uK, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact mul_le_mul_of_nonneg_left (parts_trig hν u).1 (Real.exp_pos _).le
  · intro u hu
    rw [uG, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul ?_ (parts_trig hν u).1 (norm_nonneg _) (by positivity)
    simpa only [mul_pow, neg_mul, he] using (hm u hu).2
  · unfold uW
    refine Integrable.sub' (parts_dom (C := 2) hh (by fun_prop) ?_)
      (Integrable.const_mul (parts_dom (C := 1) hx (by fun_prop) ?_) _)
    · intro u hu
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, neg_mul, abs_neg,
        abs_of_pos (mul_pos hx (Real.sinh_pos_iff.mpr hu)),
        Complex.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul ?_ (parts_trig hν u).1 (norm_nonneg _) (by positivity)
      simpa only [neg_mul, he] using (hm u hu).1
    · intro u _
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, one_mul]
      exact mul_le_mul_of_nonneg_left (parts_trig hν u).2 (Real.exp_pos _).le

/-- The two integrals in the identity converge absolutely on the entire closed strip. -/
theorem integrable_parts {x : ℝ} (hx : 0 < x) (ν : ℂ) (hν : |ν.re| ≤ 1) :
    IntegrableOn (fun u : ℝ ↦ ((x ^ 2 * Real.sinh u ^ 2 - x * Real.cosh u : ℝ) : ℂ) *
      (Real.exp (-x * Real.cosh u) : ℂ) * Complex.cosh (ν * u)) (Ioi 0) ∧
    IntegrableOn (fun u : ℝ ↦ (Real.exp (-x * Real.cosh u) : ℂ) *
      Complex.cosh (ν * u)) (Ioi 0) := by
  obtain ⟨hk, hg, _⟩ := parts_int hx hν
  exact ⟨hg, hk⟩

/-- Two integrations by parts in u with the order integral expanded on both sides. -/
theorem integral_parts {x : ℝ} (hx : 0 < x) (ν : ℂ) (hν : |ν.re| ≤ 1) :
    (∫ u in Ioi (0 : ℝ), ((x ^ 2 * Real.sinh u ^ 2 - x * Real.cosh u : ℝ) : ℂ) *
      (Real.exp (-x * Real.cosh u) : ℂ) * Complex.cosh (ν * u)) =
    ν ^ 2 * ∫ u in Ioi (0 : ℝ),
      (Real.exp (-x * Real.cosh u) : ℂ) * Complex.cosh (ν * u) := by
  obtain ⟨hk, hg, hw⟩ := parts_int hx hν
  have ha := Integrable.const_mul hk (ν ^ 2)
  have hd : IntegrableOn (fun u ↦ uG x ν u - ν ^ 2 * uK x ν u) (Ioi 0) :=
    Integrable.sub' hg ha
  have htop : Tendsto (uW x ν) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun u _ ↦ hasDerivAt_uW x ν u) hd hw
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hasDerivAt_uW x ν u) hd htop
  rw [integral_sub hg ha, integral_const_mul, uW_zero, sub_zero] at h
  exact sub_eq_zero.mp h

/-- Integration by parts for the project's K integral, including ν = 0 and both edges. -/
theorem parts {x : ℝ} (hx : 0 < x) (ν : ℂ) (hν : |ν.re| ≤ 1) :
    (∫ u in Ioi (0 : ℝ), ((x ^ 2 * Real.sinh u ^ 2 - x * Real.cosh u : ℝ) : ℂ) *
      (Real.exp (-x * Real.cosh u) : ℂ) * Complex.cosh (ν * u)) =
    ν ^ 2 * besselK ν x :=
  integral_parts hx ν hν

#check @parts
#print axioms parts_trig
#print axioms cosh_integrable
#print axioms integrable_parts
#print axioms integral_parts
#print axioms parts

end F17
end R9
end GoldbachBelowTwo.Hydra051.Independent
