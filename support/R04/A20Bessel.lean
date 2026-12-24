import ActualCosets
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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

open Projective59 SeriesBridge

/-! Quantitative estimates for the defining K integral.
The private integral comparison is adapted from Review208, Positive208.lean.
We choose the window using both the phase and C, and retain half the main term. -/
namespace A20

private def kernel (r X t : ℝ) := Real.exp (-X * Real.cosh t) * Real.cos (r*t)

private lemma real_kernel (r X : ℝ) :
    besselK (Complex.I*r) X = Complex.ofReal (∫ t in Ioi (0:ℝ), kernel r X t) := by
  rw [besselK, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with t
  rw [show Complex.I * (r:ℂ) * t = ((r*t:ℝ):ℂ) * Complex.I by push_cast; ring,
    Complex.cosh_mul_I, ← Complex.ofReal_cos, kernel, Complex.ofReal_mul]

private lemma window (r : ℝ) {C : ℝ} (hC : 1 < C) :
    ∃ d : ℝ, 0 < d ∧ Real.cosh (d/2) < C ∧
      ∀ t : ℝ, 0 < t → t ≤ d → 1/2 ≤ Real.cos (r*t) := by
  have hc : Continuous (fun t : ℝ ↦ Real.cos (r*t)) := by fun_prop
  have hh : Continuous (fun t : ℝ ↦ Real.cosh (t/2)) := by fun_prop
  have he : ∀ᶠ t in 𝓝 (0:ℝ), 1/2 < Real.cos (r*t) :=
    hc.continuousAt.eventually (lt_mem_nhds (by norm_num))
  have hf : ∀ᶠ t in 𝓝 (0:ℝ), Real.cosh (t/2) < C :=
    hh.continuousAt.eventually (gt_mem_nhds (by simpa using hC))
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (he.and hf)
  refine ⟨ε/2, by positivity, (h (y := ε/2) ?_).2, fun t ht ht' ↦ (h ?_).1.le⟩
  · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0:ℝ) < ε/2)]
    linarith
  · rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    linarith

private lemma weak_cosh (t : ℝ) : t/2 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp t, Real.exp_pos (-t)]

private lemma int_kernel (r : ℝ) {X : ℝ} (hx : 1 < X) : IntegrableOn (kernel r X) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (show -(1/2:ℝ) < 0 by norm_num) 0).mono'
    (show AEStronglyMeasurable (kernel r X) _ from
      (show Continuous (kernel r X) by unfold kernel; fun_prop).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [kernel, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
    (Real.exp_le_exp.mpr ?_)
  linarith [weak_cosh t, mul_le_mul_of_nonneg_right hx.le (Real.cosh_pos t).le]

private lemma lower {r d X t : ℝ} (hd : 0 < d) (hx : 1 < X) (ht : 0 < t)
    (hc : ∀ s : ℝ, 0 < s → s ≤ d → 1/2 ≤ Real.cos (r*s)) :
    (Ioc 0 (d/2)).indicator (fun _ ↦ Real.exp (-X * Real.cosh (d/2)) * (1/2)) t -
    Real.exp (-(X-1) * Real.cosh d) * Real.exp (-(1/2) * t) ≤ kernel r X t := by
  have hp : 0 < X := by linarith
  unfold kernel
  by_cases h : t ≤ d/2
  · rw [indicator_of_mem (show t ∈ Ioc 0 (d/2) from ⟨ht,h⟩)]
    have hm := Real.cosh_strictMonoOn.monotoneOn (show t ∈ Ici (0:ℝ) from ht.le)
      (show d/2 ∈ Ici (0:ℝ) by exact div_nonneg hd.le (by norm_num)) h
    refine (sub_le_self _ (by positivity)).trans (mul_le_mul
      (Real.exp_le_exp.mpr ?_) (hc t ht (by linarith)) (by norm_num) (Real.exp_pos _).le)
    exact mul_le_mul_of_nonpos_left hm (by linarith)
  rw [indicator_of_notMem (show t ∉ Ioc 0 (d/2) from fun j ↦ h j.2), zero_sub]
  by_cases hh : t ≤ d
  · exact le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg (Real.exp_pos _).le
      ((show (0:ℝ) ≤ 1/2 by norm_num).trans (hc t ht hh)))
  have hm := Real.cosh_strictMonoOn.monotoneOn (show d ∈ Ici (0:ℝ) from hd.le)
    (show t ∈ Ici (0:ℝ) from ht.le) (le_of_not_ge hh)
  have hl : Real.exp (-X * Real.cosh t) ≤ Real.exp (-(X-1) * Real.cosh d) *
      Real.exp (-(1/2) * t) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [weak_cosh t, mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hx.le)]
  linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (r*t)) (Real.exp_pos (-X * Real.cosh t)).le]

private lemma integrated {r d X : ℝ} (hd : 0 < d) (hx : 1 < X)
    (hc : ∀ s : ℝ, 0 < s → s ≤ d → 1/2 ≤ Real.cos (r*s)) :
    d/4 * Real.exp (-X * Real.cosh (d/2)) - 2 * Real.exp (-(X-1) * Real.cosh d) ≤
      ∫ t in Ioi (0:ℝ), kernel r X t := by
  let p := Real.exp (-X * Real.cosh (d/2)) * (1/2)
  let u := Real.exp (-(X-1) * Real.cosh d)
  have he : -(1/2:ℝ) < 0 := by norm_num
  have ha : IntegrableOn ((Ioc 0 (d/2)).indicator (fun _ ↦ p)) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr (show IntegrableOn (fun _ ↦ p) (Ioc 0 (d/2)) from
      integrableOn_const (by simp [Real.volume_Ioc]))).integrableOn
  have hb : IntegrableOn (fun t ↦ u * Real.exp (-(1/2) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi he 0).const_mul _
  refine le_trans ?_ (integral_mono_ae (ha.sub hb) (int_kernel r hx) ?_)
  · simp only [Pi.sub_apply]
    rw [integral_sub ha hb, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul, integral_const_mul, integral_exp_mul_Ioi he,
      mul_zero, Real.exp_zero]
    unfold p u
    exact le_of_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact lower hd hx ht hc

private lemma half_gap {A B d X : ℝ} (hd : 0 < d) (hab : A < B)
    (hx : (Real.log (16/d) + B) / (B-A) < X) :
    d/8 * Real.exp (-X*A) ≤ d/4 * Real.exp (-X*A) - 2 * Real.exp (-(X-1)*B) := by
  have h := (div_lt_iff₀ (sub_pos.mpr hab)).mp hx
  have he : Real.exp (Real.log (16/d) + -(X-1)*B) < Real.exp (-X*A) :=
    Real.exp_lt_exp.mpr (by linarith)
  rw [Real.exp_add, Real.exp_log (by positivity)] at he
  have hh := mul_lt_mul_of_pos_left he (show 0 < d/8 by positivity)
  rw [← mul_assoc, show d/8 * (16/d) = 2 by field_simp; ring] at hh
  linarith

/-- A phase window of width d retains an explicit lower bound beyond a finite threshold. -/
theorem bessel_window_lower (r : ℝ) {d X : ℝ} (hd : 0 < d)
    (hc : ∀ s : ℝ, 0 < s → s ≤ d → 1/2 ≤ Real.cos (r*s))
    (hx : 1 < X)
    (hx' : (Real.log (16/d) + Real.cosh d) / (Real.cosh d - Real.cosh (d/2)) < X) :
    d/8 * Real.exp (-X * Real.cosh (d/2)) ≤ (besselK (Complex.I*r) X).re := by
  have hh := Real.cosh_strictMonoOn (show d/2 ∈ Ici (0:ℝ) by exact div_nonneg hd.le (by norm_num))
    (show d ∈ Ici (0:ℝ) from hd.le) (by linarith)
  rw [real_kernel, Complex.ofReal_re]
  exact (half_gap hd hh hx').trans (integrated hd hx hc)

/-- For every fixed real order parameter, the prefactor may even be taken equal to one. -/
theorem bessel_exp_lower (r : ℝ) {C : ℝ} (hC : 1 < C) :
    ∃ R : ℝ, ∀ x : ℝ, R < x → Real.exp (-C*x) ≤ (besselK (Complex.I*r) x).re := by
  obtain ⟨d,hd,hA,hc⟩ := window r hC
  refine ⟨max (max 1 ((Real.log (16/d) + Real.cosh d) / (Real.cosh d - Real.cosh (d/2))))
    (-Real.log (d/8) / (C - Real.cosh (d/2))), fun x hx ↦ ?_⟩
  obtain ⟨hx₁,hx₂⟩ := max_lt_iff.mp hx
  obtain ⟨hx₀,hx'⟩ := max_lt_iff.mp hx₁
  refine le_trans ?_ (bessel_window_lower r hd hc hx₀ hx')
  have hl := (div_lt_iff₀ (sub_pos.mpr hA)).mp hx₂
  calc
    _ ≤ Real.exp (Real.log (d/8) + -x * Real.cosh (d/2)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log (by positivity)]

#print axioms bessel_window_lower
#print axioms bessel_exp_lower
end A20
end GoldbachBelowTwo.Hydra051.Independent
