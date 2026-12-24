import ActualCosets
import Tile60

/-! Positive real heights for the radial Fourier transform and its Whittaker
factor. The Fubini argument follows Radial60 and uses its heat Mellin identity. -/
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

namespace RealRadial
open Complex
open Radial60 (heat heat_mellin split_half sqrt_cpow)

def W (m : ℕ) (Y : ℝ) (s : ℂ) : ℂ :=
  2 * (Real.sqrt ((m:ℝ)*Y) : ℂ) * besselK (s-1/2) (2*Real.pi*(m:ℝ)*Y)

theorem evalW (m : ℕ) (Y : ℝ) (t : ℝ) : W m Y (spectral t) = Wzero t Y m := by
  unfold W spectral Wzero
  rw [add_sub_cancel_left, mul_comm (t:ℂ) Complex.I]

theorem W_natCast (m k : ℕ) (s : ℂ) : W m k s = Axis53.W m k s := rfl

/-- The scalar has exactly the division by √m used in OrbitRead59.coefficient. -/
lemma scale_W {m : ℕ} {Y : ℝ} (hm : 0 < m) (hY : 0 < Y) (s : ℂ) :
    (Y:ℂ)^s * (Real.sqrt Real.pi:ℂ) / Gamma s *
      (2 * ((Real.pi*m/Y:ℝ):ℂ)^(s-1/2) * besselK (s-1/2) (2*(Real.pi*m*Y))) =
    (Real.pi:ℂ)^s / Gamma s * (m:ℂ)^(s-1/2) / (Real.sqrt m:ℂ) * W m Y s := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have kn : (Y:ℂ)^(s-1/2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hY.ne'))
  have mn : (Real.sqrt m:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.2 hm').ne'
  rw [W, ← Complex.ofReal_natCast m,
    Real.sqrt_mul hm'.le, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (mul_pos Real.pi_pos hm').le hY.le,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le hm'.le,
    split_half hY s, split_half Real.pi_pos s,
    show 2*(Real.pi*m*Y) = 2*Real.pi*m*Y by ring]
  generalize (Y:ℂ)^(s-1/2) = z at kn ⊢
  field_simp [kn, mn]

def radial (m : ℕ) (Y : ℝ) (s : ℂ) (u : ℝ) :=
  (u:ℂ)^(s-1/2-1) * heat (Real.pi*m) Y u

theorem radial_W {m : ℕ} {Y : ℝ} (hm : 0 < m) (hY : 0 < Y) {s : ℂ} (hs : 1/2 < s.re) :
    IntegrableOn (radial m Y s) (Ioi 0) ∧
    (Y:ℂ)^s * (Real.sqrt Real.pi:ℂ) / Gamma s * (∫ u in Ioi 0, radial m Y s u) =
      (Real.pi:ℂ)^s / Gamma s * (m:ℂ)^(s-1/2) / (Real.sqrt m:ℂ) * W m Y s := by
  have hν : 0 < (s-1/2).re := by rw [sub_re, div_ofNat_re, one_re]; linarith
  have h := heat_mellin hν (mul_pos Real.pi_pos (Nat.cast_pos.mpr hm)) hY
  exact ⟨h.1, (congrArg (fun z ↦ (Y:ℂ)^s * (Real.sqrt Real.pi:ℂ) / Gamma s * z) h.2).trans
    (scale_W hm hY s)⟩

/-- Inner variable is the entire real horizontal line, outer variable positive. -/
def joint (m : ℕ) (Y : ℝ) (s : ℂ) (x u : ℝ) : ℂ :=
  ((u:ℂ)^(s-1) * Complex.exp (-((Y^2*u:ℝ):ℂ))) *
    (eAdd (-((m:ℤ):ℝ)*x) * Complex.exp (-(u:ℂ) * (x:ℂ)^2))

lemma gaussian (m : ℕ) (Y : ℝ) (s : ℂ) {u : ℝ} (hu : 0 < u) :
    (∫ x, joint m Y s x u) = (Real.sqrt Real.pi:ℂ) * radial m Y s u := by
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
      (-((Y^2*u:ℝ):ℂ)), Complex.exp_add,
    show s-1/2-1 = (s-1)-1/2 by ring, Complex.cpow_sub (s-1) (1/2) (ofReal_ne_zero.mpr hu.ne')]
  ring

theorem gaussian_W {m : ℕ} {Y : ℝ} (hm : 0 < m) (hY : 0 < Y) {s : ℂ} (hs : 1/2 < s.re) :
    IntegrableOn (fun u ↦ ∫ x, joint m Y s x u) (Ioi 0) ∧
    (Y:ℂ)^s / Gamma s * (∫ u in Ioi 0, ∫ x, joint m Y s x u) =
      (Real.pi:ℂ)^s / Gamma s * (m:ℂ)^(s-1/2) / (Real.sqrt m:ℂ) * W m Y s := by
  obtain ⟨hi,he⟩ := radial_W hm hY hs
  have e : EqOn (fun u ↦ ∫ x, joint m Y s x u)
      (fun u ↦ (Real.sqrt Real.pi:ℂ) * radial m Y s u) (Ioi 0) := fun _ hu ↦ gaussian m Y s hu
  refine ⟨(hi.const_mul (Real.sqrt Real.pi:ℂ)).congr ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx ↦ (e hx).symm)), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, ← he]; ring

lemma norm_joint (m : ℕ) (Y : ℝ) (s : ℂ) (x : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖joint m Y s x u‖ = u^(s.re-1) * Real.exp (-(Y^2*u)) * Real.exp (-u*x^2) := by
  simp only [joint, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re,
    Complex.one_re, Kl.norm_eAdd, one_mul, Complex.norm_exp,
    Complex.ofReal_re, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul]

theorem joint_int (m : ℕ) {Y : ℝ} (hY : 0 < Y) {s : ℂ} (hs : 1/2 < s.re) :
    Integrable (Function.uncurry (joint m Y s)) (volume.prod (volume.restrict (Ioi 0))) := by
  have hm : Measurable (Function.uncurry (joint m Y s)) := by
    unfold Function.uncurry joint eAdd
    fun_prop
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
    have hc : Continuous (fun x ↦ joint m Y s x u) := by unfold joint eAdd; fun_prop
    refine ((integrable_exp_neg_mul_sq (show 0 < u from hu)).const_mul
      (u^(s.re-1) * Real.exp (-(Y^2*u)))).mono' hc.aestronglyMeasurable ?_
    exact ae_of_all _ (fun x ↦ le_of_eq (norm_joint m Y s x hu))
  · have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=s.re-1-1/2) (by linarith)
      (p:=1) one_pos (b:=Y^2) (by positivity)
    refine (hi.const_mul (Real.sqrt Real.pi)).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
    change 0 < u at hu
    simp only [Function.uncurry_apply_pair, norm_joint m Y s _ hu, integral_const_mul,
      integral_gaussian, Real.sqrt_div Real.pi_pos.le, Real.rpow_one,
      Real.rpow_sub hu (s.re-1) (1/2), ← Real.sqrt_eq_rpow]
    ring

def line (m : ℕ) (Y : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  ((Y/(x^2+Y^2):ℝ):ℂ)^s * eAdd (-((m:ℤ):ℝ)*x)

lemma laplace (m : ℕ) {Y : ℝ} (hY : 0 < Y) {s : ℂ} (hs : 1/2 < s.re) (x : ℝ) :
    line m Y s x = (Y:ℂ)^s / Gamma s * ∫ u in Ioi 0, joint m Y s x u := by
  have hp : 0 < x^2+Y^2 := by positivity
  have h0 : 0 < s.re := by linarith
  have e (u : ℝ) : joint m Y s x u = eAdd (-((m:ℤ):ℝ)*x) *
      ((u:ℂ)^(s-1) * Complex.exp (-(((x^2+Y^2:ℝ):ℂ)*u))) := by
    have ex : -(((x^2+Y^2:ℝ):ℂ)*u) = -((Y^2*u:ℝ):ℂ) + -(u:ℂ)*(x:ℂ)^2 := by
      push_cast; ring
    rw [joint, ex, Complex.exp_add]; ring
  simp_rw [e]
  rw [integral_const_mul, Complex.integral_cpow_mul_exp_neg_mul_Ioi h0 hp, line,
    Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hY.le hp.le,
    ← Complex.ofReal_one, Complex.div_cpow_ofReal_nonneg zero_le_one hp.le,
    Complex.ofReal_one, one_cpow]
  field_simp [Complex.Gamma_ne_zero_of_re_pos h0]

theorem line_W {m : ℕ} {Y : ℝ} (hm : 0 < m) (hY : 0 < Y) {s : ℂ} (hs : 1/2 < s.re) :
    Integrable (line m Y s) ∧
    (∫ x, line m Y s x) =
      (Real.pi:ℂ)^s / Gamma s * (m:ℂ)^(s-1/2) / (Real.sqrt m:ℂ) * W m Y s := by
  have hi := joint_int m hY hs
  rw [show line m Y s = _ from funext (laplace m hY hs)]
  refine ⟨hi.integral_prod_left.const_mul _, ?_⟩
  rw [integral_const_mul, integral_integral_swap (f:=joint m Y s) hi]
  exact (gaussian_W hm hY hs).2

theorem line_natCast (m k : ℕ) (s : ℂ) : line m k s = Radial60.line m k s := rfl

/- At small heights one cannot use the lower bound 6 on the argument of K.
The order-two bilateral kernel controls the integrand and its order derivative
on the strip. Its integrability holds for every positive argument. -/
section Order
open Review200.PrintedRaw.Fixed (Kord Dord strip_sinh)
variable {X t : ℝ} {z : ℂ}

lemma major_integrable (hx : 0 < X) :
    IntegrableOn (fun t => Fixed.weight X t * (Real.exp t * Real.exp t)) (Ioi 0) := by
  have hi := (Radial60.bilateral_K (ν := 2) (by norm_num)
    (show 0 < X/2 by positivity)).1.norm
  refine hi.integrableOn.congr ?_
  refine ae_of_all _ fun t => ?_
  change ‖Radial60.bilateral 2 (X/2) t‖ = Fixed.weight X t * (Real.exp t * Real.exp t)
  rw [Radial60.bilateral, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_exp, two_mul (t:ℂ), Complex.add_re, Complex.ofReal_re, Real.exp_add, Fixed.weight,
    show 2 * (X/2) = X by ring]

lemma Kord_bound (X : ℝ) (hz : |z.re| ≤ 1) (ht : 0 ≤ t) :
    ‖Kord X z t‖ ≤ Fixed.weight X t * (Real.exp t * Real.exp t) := by
  have hw : 0 < Fixed.weight X t := Real.exp_pos _
  rw [Kord, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.le]
  exact mul_le_mul_of_nonneg_left ((Review200.strip_cosh hz ht).trans
    (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp ht))) hw.le

lemma Dord_bound (X : ℝ) (hz : |z.re| ≤ 1) (ht : 0 ≤ t) :
    ‖Dord X z t‖ ≤ Fixed.weight X t * (Real.exp t * Real.exp t) := by
  have hw : 0 < Fixed.weight X t := Real.exp_pos _
  rw [Dord, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.le,
    Complex.norm_real, Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (strip_sinh hz ht)
    (by linarith [Real.add_one_le_exp t]) ht (Real.exp_pos _).le) hw.le

lemma order_analytic (hx : 0 < X) : AnalyticOnNhd ℂ (fun z => besselK z X) {z | |z.re| < 1} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt Complex.continuous_re.abs continuous_const)
  intro z hz
  change |z.re| < 1 at hz
  have hs : {w : ℂ | |w.re| < 1} ∈ 𝓝 z := (isOpen_lt Complex.continuous_re.abs continuous_const).mem_nhds hz
  have hb := (major_integrable hx).integrable
  have hc (w : ℂ) : Continuous (Kord X w) := by unfold Kord Fixed.weight; fun_prop
  have hd : Continuous (Dord X z) := by unfold Dord Fixed.weight; fun_prop
  have hi : Integrable (Kord X z) (volume.restrict (Ioi 0)) := by
    refine hb.mono' (hc z).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using Kord_bound X hz.le (le_of_lt ht)
  have hd' (t : ℝ) (w : ℂ) : HasDerivAt (fun v => Kord X v t) (Dord X w t) w := by
    simpa only [Kord,Dord,one_mul] using
      (((hasDerivAt_id' w).mul_const (t:ℂ)).ccosh.const_mul (Fixed.weight X t : ℂ))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=Kord X) (F':=Dord X)
    hs (.of_forall fun w => (hc w).aestronglyMeasurable) hi hd.aestronglyMeasurable ?_ hb
    (.of_forall fun t w _ => hd' t w)).2.differentiableAt.differentiableWithinAt
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact fun w hw => Dord_bound X (le_of_lt hw) (le_of_lt ht)

end Order

theorem disk {m : ℕ} {Y : ℝ} (hm : 0 < m) (hY : 0 < Y) (t : ℝ) :
    AnalyticOnNhd ℂ (W m Y) (Metric.ball (spectral t) 1) := by
  have hx : 0 < 2*Real.pi*(m:ℝ)*Y := by positivity
  intro s hs
  have h : |(s - 1/2).re| < 1 := by
    have he : (s-1/2).re = (s - spectral t).re := by simp [spectral]
    rw [he]
    exact (Complex.abs_re_le_norm _).trans_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hs)
  have hv : AnalyticAt ℂ (fun z : ℂ => z - 1/2) s := analyticAt_id.sub analyticAt_const
  exact analyticAt_const.mul ((order_analytic hx (s - 1/2) h).comp
    (f:=fun z : ℂ => z - 1/2) hv)

/-- Evaluation of the translated series, in the normalization of `W`. -/
theorem line_hasSum_W {m : ℕ} {Y : ℝ} (hm : 0 < m) (hY : 0 < Y) {s : ℂ} (hs : 1/2 < s.re) (d : ℝ) :
    HasSum (fun j : ℤ ↦ ∫ x in (0:ℝ)..1, line m Y s (x - d - j))
      ((Real.pi:ℂ)^s / Gamma s * (m:ℂ)^(s-1/2) / (Real.sqrt m:ℂ) * W m Y s) := by
  obtain ⟨hi, he⟩ := line_W hm hY hs
  rw [← he]
  exact Tile60.hasSum_tiles hi d

/-- Keeping the Fourier test at `x` rather than `x-d-j` leaves exactly `e(-m*d)`. -/
lemma phase_eq (m : ℕ) (Y : ℝ) (s : ℂ) (d x : ℝ) (j : ℤ) :
    ((Y / ((x - d - j)^2 + Y^2) : ℝ) : ℂ)^s * eAdd (-((m:ℤ):ℝ)*x) =
      eAdd (-((m:ℤ):ℝ)*d) * line m Y s (x - d - j) := by
  have add (a b : ℝ) : eAdd (a+b) = eAdd a * eAdd b := by
    simp only [eAdd, Complex.ofReal_add, mul_add, Complex.exp_add]
  have unit : eAdd (((m:ℤ) * j : ℤ) : ℝ) = 1 := by
    rw [eAdd, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]
  rw [line, mul_left_comm (eAdd _), ← add,
    show -((m:ℤ):ℝ)*d + -((m:ℤ):ℝ)*(x-d-j) =
      -((m:ℤ):ℝ)*x + (((m:ℤ) * j : ℤ) : ℝ) by rw [Int.cast_mul]; ring,
    add, unit, mul_one]

/-- The original Fourier projection, with only the radial factor shifted. -/
theorem phase_hasSum_W {m : ℕ} {Y : ℝ} (hm : 0 < m) (hY : 0 < Y) {s : ℂ} (hs : 1/2 < s.re)
    (d : ℝ) :
    HasSum (fun j : ℤ ↦ ∫ x in (0:ℝ)..1,
      ((Y / ((x - d - j)^2 + Y^2) : ℝ) : ℂ)^s * eAdd (-((m:ℤ):ℝ)*x))
      (eAdd (-((m:ℤ):ℝ)*d) *
        ((Real.pi:ℂ)^s / Gamma s * (m:ℂ)^(s-1/2) / (Real.sqrt m:ℂ) * W m Y s)) := by
  simp_rw [phase_eq, intervalIntegral.integral_const_mul]
  exact (line_hasSum_W hm hY hs d).mul_left _

/-- Projection at a genuine positive real height, with the same test as Axis53.A. -/
def A (E : Review208.Series) (m : ℕ) (Y : ℝ) (hY : 0 < Y) (s : ℂ) : ℂ :=
  ∫ x in (0:ℝ)..1, E (Review208.upperLine Y hY x) s * eAdd (-((m:ℤ):ℝ)*x)

theorem A_natCast (E : Review208.Series) (m : ℕ) {k : ℕ} (hk : 0 < k) :
    A E m k (Nat.cast_pos.mpr hk) = Axis53.A E m k := by
  funext s
  simp only [A, Axis53.A, Review208.line_nat hk, one_smul]

/-- Transfer at a specified regular point. This pointwise formulation also
works for a continuum of heights when regularity is known at every height. -/
theorem cross_at {m : ℕ} {Y Z : ℝ} (hm : 0 < m) (hY : 0 < Y) (hZ : 0 < Z)
    {f g : ℂ → ℂ} (ha : MeromorphicOn f univ) (hb : MeromorphicOn g univ)
    (he : ∀ s : ℂ, 1 < s.re → f s * W m Z s = g s * W m Y s) {t : ℝ}
    (hta : ContinuousAt f (spectral t)) (htb : ContinuousAt g (spectral t)) :
    f (spectral t) * Wzero t Z m = g (spectral t) * Wzero t Y m := by
  let U := Metric.ball (spectral t) 1
  let F := f * W m Z - g * W m Y
  have h0 : spectral t ∈ U := Metric.mem_ball_self one_pos
  have wa := disk hm hY t
  have wb := disk hm hZ t
  have hF : MeromorphicOn F U := by
    intro s hs
    exact ((ha s (Set.mem_univ _)).mul (wb s hs).meromorphicAt).sub
      ((hb s (Set.mem_univ _)).mul (wa s hs).meromorphicAt)
  let z := spectral t + (3:ℂ)/4
  have hz : z ∈ U := by
    change dist (spectral t + (3:ℂ)/4) (spectral t) < 1
    rw [dist_eq_norm, add_sub_cancel_left, norm_div]
    norm_num
  have hr : 1 < z.re := by norm_num [z, spectral]
  have htop : meromorphicOrderAt F z = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have hh : ∀ᶠ s : ℂ in 𝓝 z, 1 < s.re := (Complex.isOpen_re_gt 1).mem_nhds hr
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with s hs
    exact sub_eq_zero.mpr (he s hs)
  have ht := hF.meromorphicOrderAt_eq_top_of_isPreconnected
    (convex_ball (spectral t) 1).isPreconnected hz h0 htop
  have hc : ContinuousAt F (spectral t) :=
    (hta.mul (wb _ h0).continuousAt).sub (htb.mul (wa _ h0).continuousAt)
  have hv : Tendsto F (𝓝[≠] (spectral t)) (𝓝 0) :=
    tendsto_const_nhds.congr' ((meromorphicOrderAt_eq_top_iff.mp ht).mono fun _ h => h.symm)
  have hv' : F (spectral t) = 0 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hv
  rw [← evalW, ← evalW]
  exact sub_eq_zero.mp hv'

/-- Two fixed real heights. No division by a possibly vanishing K value. -/
theorem cross {m : ℕ} {Y Z : ℝ} (hm : 0 < m) (hY : 0 < Y) (hZ : 0 < Z)
    {E : Review208.Series}
    (ha : MeromorphicOn (A E m Y hY) univ) (hb : MeromorphicOn (A E m Z hZ) univ)
    (he : ∀ s : ℂ, 1 < s.re → A E m Y hY s * W m Z s = A E m Z hZ s * W m Y s) :
    ∀ᵐ t : ℝ, A E m Y hY (spectral t) * Wzero t Z m =
      A E m Z hZ (spectral t) * Wzero t Y m := by
  filter_upwards [Review208.regular_ae ha, Review208.regular_ae hb] with t hta htb
  exact cross_at hm hY hZ ha hb he hta.continuousAt htb.continuousAt

#print axioms evalW
#print axioms line_W
#print axioms phase_hasSum_W
#print axioms disk
#print axioms A_natCast
#print axioms cross_at
#print axioms cross

end RealRadial
end GoldbachBelowTwo.Hydra051.Independent
