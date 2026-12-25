import RayRows051
import GammaRay051
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Appendix R.3: integrate a Fourier row of dilates, with genuine absolute
convergence.  The radial Mellin evaluation is separate from the row argument.
The frequency is `i+1` on both rays; no value at frequency zero is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set
namespace GoldbachBelowTwo.Hydra051.FoldPairs.RaySum
open Calibration Calibration.Split Calibration.GammaRay

/-- Fubini with an a.e. `HasSum` witness.  In particular the integral on the
right is an actual Bochner integral, even if the value of the sum is zero. -/
theorem integral_series {X ι : Type*} [MeasurableSpace X] [Countable ι] {μ : Measure X}
    {f : ι → X → ℂ} {g : X → ℂ}
    (hi : ∀ i, Integrable (f i) μ)
    (hs : Summable (fun i => ∫ t, ‖f i t‖ ∂μ))
    (hg : ∀ᵐ t ∂μ, HasSum (fun i => f i t) (g t)) :
    Integrable g μ ∧ HasSum (fun i => ∫ t, f i t ∂μ) (∫ t, g t ∂μ) := by
  have he : (fun t => ∑' i, f i t) =ᵐ[μ] g := hg.mono fun _ h => h.tsum_eq
  have ht : Integrable (fun t => ∑' i, f i t) μ := by
    refine ⟨AEStronglyMeasurable.tsum (fun i => (hi i).1), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono (g := fun t => ∑' i, ‖f i t‖ₑ)
      (fun _ => eNorm_tsum_le_tsum_eNorm)) ?_
    rw [lintegral_tsum (fun i => (hi i).1.aemeasurable.eNorm)]
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (fun t => norm_nonneg (f i t))) hs]
    exact ENNReal.ofReal_lt_top
  refine ⟨ht.congr he, ?_⟩
  rw [← integral_congr_ae he]
  exact hasSum_integral_of_summable_integral_norm hi hs

/-- Exact L¹ cost of a single positive-frequency term.  The Jacobian cancels
one factor of `n`, leaving precisely the norm of `LSeries.term`. -/
theorem cost (a : ℕ → ℂ) (s : ℂ) (f : ℝ → ℂ) {n : ℕ} (hn : 0 < n) :
    (∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ (s - 1) * (a n * f (n * t))‖) =
      ‖LSeries.term a s n‖ * ∫ u : ℝ in Ioi 0, ‖(u : ℂ) ^ (s - 1) * f u‖ := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let g (u : ℝ) := ‖(u : ℂ) ^ (s - 1) * f u‖
  have he : EqOn (fun t : ℝ => ‖(t : ℂ) ^ (s - 1) * (a n * f (n * t))‖)
      (fun t => (‖LSeries.term a s n‖ * (n : ℝ)) * g (n * t)) (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    have hns : (n : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hc h.1
    have eq : (t : ℂ) ^ (s - 1) * (a n * f (n * t)) =
        (LSeries.term a s n * (n : ℂ)) * ((↑((n : ℝ) * t) : ℂ) ^ (s - 1) * f (n * t)) := by
      rw [LSeries.term_of_ne_zero hn.ne', Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hp.le ht'.le, Complex.ofReal_natCast,
        Complex.cpow_sub s 1 hc, Complex.cpow_one]
      field_simp
    dsimp only [g]
    rw [eq, norm_mul, norm_mul (LSeries.term a s n), Complex.norm_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    integral_comp_mul_left_Ioi g 0 hp, mul_zero, smul_eq_mul]
  unfold g
  rw [mul_assoc, ← mul_assoc (n : ℝ), mul_inv_cancel₀ hp.ne', one_mul]

/-- Integrate a row of positive dilates.  Both the Mellin kernel and the
Dirichlet series are assumed absolutely convergent only at this one `s`.
No summability or uniformity in `t` is needed beyond the given Fourier sum. -/
theorem dilates {a : ℕ → ℂ} {f H : ℝ → ℂ} {s A : ℂ}
    (hf : HasMellin f s A) (ha : LSeriesSummable a s)
    (hH : ∀ t : ℝ, 0 < t → HasSum (fun i : ℕ => a (i+1) * f (↑(i+1 : ℕ) * t)) (H t)) :
    HasMellin H s (A * LSeries a s) := by
  let F (i : ℕ) (t : ℝ) := (t : ℂ) ^ (s - 1) * (a (i+1) * f (↑(i+1 : ℕ) * t))
  have hi (i : ℕ) : IntegrableOn (F i) (Ioi 0) := by
    have hp : 0 < ((i+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
    exact ((MellinConvergent.comp_mul_left hp).mpr hf.1).const_smul (a (i+1))
  have hs : Summable (fun i => ∫ t in Ioi 0, ‖F i t‖) := by
    have hn := (summable_nat_add_iff 1).mpr (summable_norm_iff.mpr (show Summable _ from ha))
    exact (hn.mul_right (∫ u : ℝ in Ioi 0, ‖(u : ℂ) ^ (s - 1) * f u‖)).congr
      (fun i => (cost a s f (Nat.succ_pos i)).symm)
  have he : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      HasSum (fun i => F i t) ((t : ℂ) ^ (s - 1) * H t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hH t ht).mul_left _
  obtain ⟨hconv, hint⟩ := integral_series hi hs he
  refine ⟨hconv, hint.unique ?_⟩
  have hs' : HasSum (fun i : ℕ => LSeries.term a s (i+1)) (LSeries a s) := by
    have e := (hasSum_nat_add_iff' 1).mpr (show HasSum _ _ from ha.LSeriesHasSum)
    simpa only [Finset.sum_range_one, LSeries.term_zero, sub_zero] using e
  refine (hs'.mul_left A).congr_fun fun i => ?_
  have hp : 0 < ((i+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
  change mellin (fun t => a (i+1) • f (↑(i+1 : ℕ) * t)) s = _
  rw [mellin_const_smul, mellin_comp_mul_left f s hp, hf.2, smul_eq_mul, smul_eq_mul,
    LSeries.term_of_ne_zero (Nat.succ_ne_zero i), Complex.ofReal_natCast, Complex.cpow_neg,
    div_eq_mul_inv]
  ring

/-! The actual two factors, before any reflection or analytic continuation. -/

/-- `rayData` separates off the Gamma product; this is not `GammaRay.B`. -/
def base (q : ℕ) (x : ℝ) : ℂ := prefactor q x * ↑((2 : ℝ) ^ (x - 3/2))

theorem base_ne_zero {q : ℕ} (hq : 0 < q) (x : ℝ) : base q x ≠ 0 := by
  have hπ : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hp := div_pos (Nat.cast_pos.mpr hq : 0 < (q : ℝ)) hπ
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (div_pos (Real.rpow_pos_of_pos hp x) (Real.sqrt_pos_of_pos hπ)).ne')
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos two_pos _).ne')

/-- In the normalized variable `u=2πnt/q`, use `f u=√u Kν(u)` for the value,
and `f u=u√u Kν(u)` for the normal derivative. -/
def scaled (q : ℕ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  f (2 * Real.pi / q * t) / (Real.sqrt (2 * Real.pi) : ℂ)

theorem scaled_mellin {q : ℕ} (hq : 0 < q) {f : ℝ → ℂ} {x : ℝ} {A : ℂ}
    (h : HasMellin f x A) : HasMellin (scaled q f) x (prefactor q x * A) := by
  have hπ : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hp := div_pos hπ (Nat.cast_pos.mpr hq : 0 < (q : ℝ))
  refine ⟨((MellinConvergent.comp_mul_left hp).mpr h.1).div_const _, ?_⟩
  unfold scaled prefactor
  rw [mellin_div_const, mellin_comp_mul_left f _ hp, h.2, smul_eq_mul, Complex.cpow_neg,
    ← Complex.ofReal_cpow hp.le, ← Complex.ofReal_inv, ← Real.inv_rpow hp.le,
    inv_div, Complex.ofReal_div]
  ring

theorem raise_mellin {f : ℝ → ℂ} {x : ℝ} {A : ℂ} (h : HasMellin f ↑(x+1) A) :
    HasMellin (fun u => (u : ℂ) * f u) x A := by
  rw [Complex.ofReal_add, Complex.ofReal_one] at h
  have hm : HasMellin (fun u => (u : ℂ) ^ (1 : ℂ) • f u) x A :=
    ⟨MellinConvergent.cpow_smul.mpr h.1, (mellin_cpow_smul f x 1).trans h.2⟩
  simpa only [Complex.cpow_one, smul_eq_mul] using hm

/-- A pair on *one* ray. The derivative has exactly the same coefficient
sequence and Mellin variable as the value. No cancellation of a series. -/
theorem pair {q : ℕ} (hq : 0 < q) {f H D : ℝ → ℂ} {x : ℝ} {α β : ℂ} {a : ℕ → ℂ}
    (h0 : HasMellin f x (B₀ α β x)) (h1 : HasMellin f ↑(x+1) (B₀ α β (x+1)))
    (ha : LSeriesSummable a x)
    (hv : ∀ t : ℝ, 0 < t → HasSum
      (fun i : ℕ => a (i+1) * scaled q f (↑(i+1 : ℕ) * t)) (H t))
    (hd : ∀ t : ℝ, 0 < t → HasSum (fun i : ℕ => a (i+1) *
      scaled q (fun u => (u : ℂ) * f u) (↑(i+1 : ℕ) * t)) (D t)) :
    HasMellin H x (base q x * G α β x * LSeries a x) ∧
    HasMellin D x (base q x * (2 * G α β (x+1)) * LSeries a x) := by
  have hv' := dilates (scaled_mellin hq h0) ha hv
  have hd' := dilates (scaled_mellin hq (raise_mellin h1)) ha hd
  have e : prefactor q x * B₀ α β (x+1) = base q x * (2 * G α β (x+1)) := by
    unfold B₀ base
    rw [show x + 1 - 3/2 = x - 3/2 + 1 by ring,
      Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [e] at hd'
  rw [B₀, ← mul_assoc] at hv'
  exact ⟨hv', hd'⟩

/-- The raw radial argument and value on the actual ray, not yet rewritten
as a Dirichlet coefficient times a dilate. -/
def arg (q n : ℕ) (t : ℝ) : ℝ := 2 * Real.pi * n * t / q

def mode (q : ℕ) (ε σ : ℝ) (c : ℕ → ℂ) (k : ℝ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  c n * (Real.sqrt (t/q) : ℂ) * k (arg q n t) * phase q ε σ n

def radial (k : ℝ → ℂ) (u : ℝ) : ℂ := (Real.sqrt u : ℂ) * k u

/-- Both Fourier expansions at every positive height, with `c n=2√n ρ(n)`
for W normalization. `H` is already zero-mode subtracted. -/
def Fourier (q : ℕ) (ε σ : ℝ) (c : ℕ → ℂ) (k H D : ℝ → ℂ) : Prop :=
  (∀ t : ℝ, 0 < t → HasSum (fun i : ℕ => mode q ε σ c k (i+1) t) (H t)) ∧
  (∀ t : ℝ, 0 < t → HasSum (fun i : ℕ =>
    (arg q (i+1) t : ℂ) * mode q ε σ c k (i+1) t) (D t))

theorem mode_eq (q : ℕ) (ε σ : ℝ) (c : ℕ → ℂ) (k : ℝ → ℂ) {n : ℕ} (hn : 0 < n)
    (t : ℝ) : a q ε σ c n * scaled q (radial k) (n * t) = mode q ε σ c k n t := by
  have hp := mul_pos (two_pos : (0 : ℝ) < 2) Real.pi_pos
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h₁ := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hp).ne'
  have h₂ := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hnr).ne'
  have he : 2 * Real.pi / q * ((n : ℝ) * t) = arg q n t := by unfold arg; ring
  have hr : Real.sqrt (arg q n t) = Real.sqrt (2 * Real.pi) * Real.sqrt n * Real.sqrt (t/q) := by
    rw [show arg q n t = (2 * Real.pi * n) * (t / q) by unfold arg; ring,
      Real.sqrt_mul (mul_pos hp hnr).le, Real.sqrt_mul hp.le]
  unfold scaled radial mode a
  rw [he, hr, Complex.ofReal_mul, Complex.ofReal_mul]
  field_simp

theorem Fourier.mellin {q : ℕ} (hq : 0 < q) {ε σ : ℝ} {c : ℕ → ℂ} {k H D : ℝ → ℂ}
    {x : ℝ} {α β : ℂ} (h : Fourier q ε σ c k H D)
    (h0 : HasMellin (radial k) x (B₀ α β x))
    (h1 : HasMellin (radial k) ↑(x+1) (B₀ α β (x+1)))
    (ha : LSeriesSummable (a q ε σ c) x) :
    HasMellin H x (base q x * G α β x * LSeries (a q ε σ c) x) ∧
    HasMellin D x (base q x * (2 * G α β (x+1)) * LSeries (a q ε σ c) x) := by
  refine pair hq h0 h1 ha (fun t ht => (h.1 t ht).congr_fun fun i =>
    mode_eq q ε σ c k (Nat.succ_pos i) t) ?_
  intro t ht
  refine (h.2 t ht).congr_fun fun i => ?_
  rw [← mode_eq q ε σ c k (Nat.succ_pos i) t]
  unfold scaled
  rw [show 2 * Real.pi / q * ((↑(i+1 : ℕ) : ℝ) * t) = arg q (i+1) t by unfold arg; ring]
  ring

/-- For `x > M+1`, the raw polynomial bound suffices for this pair. -/
theorem Fourier.of_power {q : ℕ} (hq : 0 < q) {ε σ M x : ℝ} {c : ℕ → ℂ} {k H D : ℝ → ℂ}
    {α β : ℂ} (h : Fourier q ε σ c k H D)
    (hg : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ C * (n : ℝ) ^ (M + 1/2))
    (hx : M + 1 < x) (h0 : HasMellin (radial k) x (B₀ α β x))
    (h1 : HasMellin (radial k) ↑(x+1) (B₀ α β (x+1))) :
    HasMellin H x (base q x * G α β x * LSeries (a q ε σ c) x) ∧
    HasMellin D x (base q x * (2 * G α β (x+1)) * LSeries (a q ε σ c) x) :=
  h.mellin hq h0 h1 (summable_of_power q ε σ hg hx)

/-! The same absolute convergence also supplies *all* moments of the upper
half of each ray.  Thus no separate analyticity or pointwise decay assumption
is necessary for the high integrals in `rayData`. -/

def upper (f : ℝ → ℂ) (s : ℂ) : ℂ := ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (s - 1) * f t

def high (f : ℝ → ℂ) (x : ℝ) : ℂ := upper f x

theorem upper_integrable {f : ℝ → ℂ} (hf : ∀ᶠ x : ℝ in atTop, MellinConvergent f x)
    (s : ℂ) : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * f t) (Ioi 1) := by
  obtain ⟨x, hx, hxs⟩ := (hf.and (eventually_ge_atTop s.re)).exists
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((x : ℂ) - 1) * f t) (Ioi 1) :=
    IntegrableOn.mono_set hx (Ioi_subset_Ioi zero_le_one)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (s - x))
      (volume.restrict (Ioi 1)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact continuousOn_of_forall_continuousAt fun t ht =>
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt (zero_lt_one.trans ht)))
  refine hi.norm.mono' ((hmeas.mul hi.1).congr ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans ht))
    rw [Pi.mul_apply, ← mul_assoc, ← Complex.cpow_add _ _ hn, sub_add_sub_cancel]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht', Complex.sub_re,
      Complex.ofReal_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith)) (norm_nonneg _)

open Topology in
theorem upper_diff {f : ℝ → ℂ} (hf : ∀ᶠ x : ℝ in atTop, MellinConvergent f x) :
    Differentiable ℂ (upper f) := by
  intro s
  let μ := volume.restrict (Ioi (1 : ℝ))
  let F (z : ℂ) (t : ℝ) := (t : ℂ) ^ (z - 1) * f t
  let D (z : ℂ) (t : ℝ) := F z t * (Real.log t : ℂ)
  have hi (z : ℂ) : Integrable (F z) μ := upper_integrable hf z
  have hD : AEStronglyMeasurable (D s) μ := by
    refine (hi s).1.mul (g := fun t => (Real.log t : ℂ)) ?_
    refine (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono ?_)).aestronglyMeasurable
      measurableSet_Ioi
    intro t ht
    exact ne_of_gt (zero_lt_one.trans ht)
  have hb : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball s 1, ‖D z t‖ ≤ ‖F (s+2) t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    have ht' : 0 < t := zero_lt_one.trans ht
    have h1 : 1 ≤ t := le_of_lt ht
    have hz' := (Complex.re_le_norm _).trans (mem_ball_iff_norm.mp hz).le
    rw [Complex.sub_re] at hz'
    simp only [D, F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht', Complex.sub_re,
      Complex.add_re, Complex.one_re, show (2 : ℂ).re = 2 by norm_num, Complex.norm_of_nonneg (Real.log_nonneg h1)]
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left (Real.log_le_self ht'.le) (Real.rpow_nonneg ht'.le _)).trans ?_
    rw [← Real.rpow_add_one ht'.ne']
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hd : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball s 1,
      HasDerivAt (fun w => F w t) (D z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z _
    have ht' : 0 < t := zero_lt_one.trans ht
    have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht'.ne'
    have e : HasDerivAt (fun w : ℂ => (t : ℂ) ^ (w - 1))
        ((t : ℂ) ^ (z - 1) * (Real.log t : ℂ)) z := by
      convert ((hasDerivAt_id' z).sub_const 1).const_cpow (Or.inl hn) using 1
      rw [Complex.ofReal_log ht'.le]; ring
    unfold D F
    rw [mul_right_comm]
    exact e.mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall fun z => (hi z).1) (hi s) hD hb (hi (s+2)).norm hd).2.differentiableAt

theorem high_analytic {f : ℝ → ℂ} (hf : ∀ᶠ x : ℝ in atTop, MellinConvergent f x) :
    AnalyticOnNhd ℝ (high f) univ := by
  intro x _
  have h : AnalyticAt ℝ (upper f) (x : ℂ) := ((upper_diff hf).analyticAt _).restrictScalars
  exact h.comp (Complex.ofRealCLM.analyticAt x)

/-! Move the low end to the other ray by the real inversion.  Only the two
pointwise reflections are used.  Cutting at `1` is harmless for volume. -/

private theorem low_inv (f : ℝ → ℂ) (s : ℂ) :
    (∫ t : ℝ in Ioo 0 1, (t : ℂ) ^ (s - 1) * f t⁻¹) = upper f (-s) := by
  let g := (Ioi (1 : ℝ)).indicator f
  have he : upper f (-s) = mellin g (-s) := by
    unfold upper mellin g
    simp_rw [← indicator_smul, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1)), smul_eq_mul]
  rw [he, ← mellin_comp_inv]
  have ei : (∫ t : ℝ in Ioo 0 1, (t : ℂ) ^ (s - 1) * f t⁻¹) =
      ∫ t : ℝ in Ioi 0, (Ioo (0 : ℝ) 1).indicator
        (fun t => (t : ℂ) ^ (s - 1) * f t⁻¹) t := by
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
  rw [ei]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  change (Ioo (0 : ℝ) 1).indicator _ t = (t : ℂ) ^ (s - 1) * (Ioi (1 : ℝ)).indicator f t⁻¹
  simp only [indicator, mem_Ioo, mem_Ioi, one_lt_inv₀ ht, ht, true_and]
  split <;> simp

/-- Split a genuinely convergent full transform. `c` is the low-end correction
and `g` may carry a minus sign. No behavior at the cut point is assumed. -/
theorem reflect {f g c : ℝ → ℂ} {x : ℝ} {C : ℂ}
    (hf : MellinConvergent f x) (hc : HasMellin c x C)
    (lo : ∀ t : ℝ, 0 < t → t < 1 → f t - c t = g t⁻¹)
    (hi : ∀ t : ℝ, 1 < t → c t = 0) :
    mellin f x = high f x + high g (-x) + C := by
  have hm := hasMellin_sub hf hc.1
  let F (t : ℝ) := (t : ℂ) ^ ((x : ℂ) - 1) * (f t - c t)
  have hF : IntegrableOn F (Ioi 0) := hm.1
  have low : (∫ t in Ioc 0 1, F t) = high g (-x) := by
    rw [integral_Ioc_eq_integral_Ioo, high, Complex.ofReal_neg, ← low_inv]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by unfold F; rw [lo t ht.1 ht.2]
  have up : (∫ t in Ioi 1, F t) = high f x := by
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by unfold F; rw [hi t ht, sub_zero]
  have cut : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    disjoint_left.mpr fun _ ht hu => (not_lt_of_ge ht.2) hu
  have e : (∫ t in Ioi 0, F t) = mellin f x - C := hm.2.trans (by rw [hc.2])
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union cut measurableSet_Ioi (hF.mono_set Ioc_subset_Ioi_self)
      (hF.mono_set (Ioi_subset_Ioi zero_le_one)), low, up, add_comm] at e
  exact sub_eq_iff_eq_add.mp e.symm

private def lowPow (a : ℂ) : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator (fun t => (t : ℂ) ^ a)
private def lowTerm (a p : ℂ) (t : ℝ) := p * (lowPow (-a) t - lowPow a t)

private theorem lowTerm_mellin {a : ℂ} (p : ℂ) {x : ℝ} (hx : |a.re| < x) :
    HasMellin (lowTerm a p) x (p * (1 / ((x : ℂ) - a) - 1 / ((x : ℂ) + a))) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hx
  have h₁ := hasMellin_cpow_Ioc (-a) (s := x) (by rw [Complex.ofReal_re, Complex.neg_re]; linarith)
  have h₂ := hasMellin_cpow_Ioc a (s := x) (by rw [Complex.ofReal_re]; linarith)
  have hd := hasMellin_sub h₁.1 h₂.1
  have h := hasMellin_const_smul hd.1 p
  rw [hd.2, h₁.2, h₂.2, ← sub_eq_add_neg] at h
  exact h

private theorem lowTerm_eq (a p : ℂ) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    lowTerm a p t = p * ((↑(t⁻¹) : ℂ) ^ a - (t : ℂ) ^ a) := by
  have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, hu.le⟩
  have hn : (t : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ht.le]; exact Real.pi_pos.ne
  simp only [lowTerm, lowPow, indicator_of_mem hm, Complex.ofReal_inv,
    Complex.inv_cpow _ _ hn, Complex.cpow_neg]

/-- The two powers in ray-height units, with positive inverse-height term. -/
theorem reflect_value {f g : ℝ → ℂ} {α β p r : ℂ} {x : ℝ}
    (hf : MellinConvergent f x) (hx : max |α.re| |β.re| < x)
    (h : ∀ t : ℝ, 0 < t → f t + dc α β p r t = g t⁻¹ + dc α β p r t⁻¹) :
    mellin f x = high f x + high g (-x) + remainder α β p r x := by
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hx
  have h₁ := lowTerm_mellin p ha
  have h₂ := lowTerm_mellin r hb
  have he := hasMellin_add h₁.1 h₂.1
  rw [h₁.2, h₂.2] at he
  refine reflect hf he ?_ ?_
  · intro t ht hu
    rw [lowTerm_eq α p ht hu, lowTerm_eq β r ht hu]
    have e := h t ht
    unfold dc at e
    linear_combination e
  · intro t ht
    have hn : t ∉ Ioc (0 : ℝ) 1 := fun h => (not_lt_of_ge h.2) ht
    simp [lowTerm, lowPow, hn]

/-- The normal derivative is odd under inversion, on either ray. -/
theorem reflect_normal {f g : ℝ → ℂ} {x : ℝ} (hf : MellinConvergent f x)
    (h : ∀ t : ℝ, 0 < t → f t = -g t⁻¹) : mellin f x = high f x - high g (-x) := by
  have hc : HasMellin (fun _ => (0 : ℂ)) x 0 := by simp [HasMellin, MellinConvergent, mellin]
  have he := reflect (g := fun t => -g t) hf hc
    (fun t ht _ => by rw [sub_zero, h t ht]) (fun _ _ => rfl)
  simpa only [high, upper, mul_neg, integral_neg, add_zero, sub_eq_add_neg] using he

/-! Connect the two *different* additive twists to the existing consumer. -/

/-- Pointwise inversion only in one direction. Here `H,J` are value rows
with the common zero mode removed, `D,E` are the normalized derivatives. -/
def Reflection (α β p r : ℂ) (H J D E : ℝ → ℂ) : Prop :=
  (∀ t : ℝ, 0 < t → H t + dc α β p r t = J t⁻¹ + dc α β p r t⁻¹) ∧
  (∀ t : ℝ, 0 < t → D t = -E t⁻¹)

section Assemble
variable {q : ℕ} {σ : ℝ} {α β p r : ℂ} {c : ℕ → ℂ} {k H J D E : ℝ → ℂ}

theorem Reflection.symm (h : Reflection α β p r H J D E) : Reflection α β p r J H E D := by
  constructor
  · intro t ht
    simpa only [inv_inv] using (h.1 t⁻¹ (inv_pos.mpr ht)).symm
  · intro t ht
    simpa only [inv_inv, neg_neg] using (congrArg Neg.neg (h.2 t⁻¹ (inv_pos.mpr ht))).symm

theorem twist_minus {s : ℂ} (hs : LSeriesSummable (a q 1 σ c) s) :
    LSeriesSummable (a q (-1) σ c) s :=
  (summable_iff _ _ _ _ _).mpr ((summable_iff _ _ _ _ _).mp hs)

/-- The literal four equalities in `FoldPairs.rayData`, at an individual real
point. There is no evaluation at a negative argument of a Dirichlet series. -/
theorem four_at (hq : 0 < q) (hp : Fourier q 1 σ c k H D) (hm : Fourier q (-1) σ c k J E)
    (hr : Reflection α β p r H J D E) {x : ℝ} (hx : max |α.re| |β.re| < x)
    (h0 : HasMellin (radial k) x (B₀ α β x))
    (h1 : HasMellin (radial k) ↑(x+1) (B₀ α β (x+1)))
    (hs : LSeriesSummable (a q 1 σ c) x) :
    high H x + high J (-x) + remainder α β p r x =
      base q x * G α β x * LSeries (a q 1 σ c) x ∧
    high D x - high E (-x) =
      base q x * (2 * G α β (x+1)) * LSeries (a q 1 σ c) x ∧
    high J x + high H (-x) + remainder α β p r x =
      base q x * G α β x * LSeries (a q (-1) σ c) x ∧
    high E x - high D (-x) =
      base q x * (2 * G α β (x+1)) * LSeries (a q (-1) σ c) x := by
  obtain ⟨u,v⟩ := hp.mellin hq h0 h1 hs
  obtain ⟨w,y⟩ := hm.mellin hq h0 h1 (twist_minus hs)
  exact ⟨(reflect_value u.1 hx hr.1).symm.trans u.2, (reflect_normal v.1 hr.2).symm.trans v.2,
    (reflect_value w.1 hx hr.symm.1).symm.trans w.2, (reflect_normal y.1 hr.symm.2).symm.trans y.2⟩

/-- The only kernel input: convergence and evaluation of *one* radial moment
on a real tail. The derivative evaluation at `x+1` is obtained by translation. -/
def RadialTail (k : ℝ → ℂ) (α β : ℂ) : Prop :=
  ∀ᶠ x : ℝ in atTop, HasMellin (radial k) x (B₀ α β x)

/-- The actual witnesses, before existential packaging. -/
theorem transforms {s : ℂ} (hq : 0 < q)
    (hp : Fourier q 1 σ c k H D) (hm : Fourier q (-1) σ c k J E)
    (hr : Reflection α β p r H J D E) (hk : RadialTail k α β)
    (hs : LSeriesSummable (a q 1 σ c) s) :
    AnalyticOnNhd ℝ (high H) univ ∧ AnalyticOnNhd ℝ (high J) univ ∧
    AnalyticOnNhd ℝ (high D) univ ∧ AnalyticOnNhd ℝ (high E) univ ∧
    ∀ᶠ x : ℝ in atTop,
    high H x + high J (-x) + remainder α β p r x =
      base q x * G α β x * LSeries (a q 1 σ c) x ∧
    high D x - high E (-x) =
      base q x * (2 * G α β (x+1)) * LSeries (a q 1 σ c) x ∧
    high J x + high H (-x) + remainder α β p r x =
      base q x * G α β x * LSeries (a q (-1) σ c) x ∧
    high E x - high D (-x) =
      base q x * (2 * G α β (x+1)) * LSeries (a q (-1) σ c) x := by
  have ht : ∀ᶠ x : ℝ in atTop, HasMellin (radial k) x (B₀ α β x) ∧
      HasMellin (radial k) ↑(x+1) (B₀ α β (x+1)) ∧ LSeriesSummable (a q 1 σ c) x := by
    filter_upwards [hk, (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually hk,
      eventually_ge_atTop s.re] with x h0 h1 hx
    exact ⟨h0, h1, hs.of_re_le_re hx⟩
  have hc : ∀ᶠ x : ℝ in atTop, MellinConvergent H x ∧ MellinConvergent J x ∧
      MellinConvergent D x ∧ MellinConvergent E x := by
    filter_upwards [ht] with x h
    obtain ⟨u,v⟩ := hp.mellin hq h.1 h.2.1 h.2.2
    obtain ⟨w,y⟩ := hm.mellin hq h.1 h.2.1 (twist_minus h.2.2)
    exact ⟨u.1,w.1,v.1,y.1⟩
  refine ⟨high_analytic (hc.mono fun _ h => h.1), high_analytic (hc.mono fun _ h => h.2.1),
    high_analytic (hc.mono fun _ h => h.2.2.1), high_analytic (hc.mono fun _ h => h.2.2.2), ?_⟩
  filter_upwards [ht,eventually_gt_atTop (max |α.re| |β.re|)] with x h hx
  exact four_at hq hp hm hr hx h.1 h.2.1 h.2.2

/-- A single absolute convergence witness for the plus twist suffices.
The high transforms, their analyticity, the correction and the minus twist
are outputs. `row` allows either raw K or W columns. -/
theorem assemble {row : ℕ → ℂ} {s : ℂ} (hq : 0 < q)
    (hp : Fourier q 1 σ c k H D) (hm : Fourier q (-1) σ c k J E)
    (hr : Reflection α β p r H J D E) (hk : RadialTail k α β)
    (hs : LSeriesSummable (a q 1 σ c) s)
    (hw : ∀ i : ℕ, ∃ v : ℂ, v ≠ 0 ∧ a q 1 σ c (i+1) = v * row i) :
    FoldPairs.rayData row α β := by
  obtain ⟨hi,hj,hd,he,form⟩ := transforms hq hp hm hr hk hs
  refine ⟨a q 1 σ c, a q (-1) σ c, high H, high J, high D, high E, base q, s.re, p, r,
    hi, hj, hd, he, hs.le_const_mul_rpow, hw, ?_⟩
  exact form.mono fun x h => ⟨base_ne_zero hq x, h⟩

/-- Raw `c n` indexed at `n=1,2,...`; the output is indexed from zero. -/
theorem rayData_K {M : ℝ} (hq : 0 < q)
    (hp : Fourier q 1 σ c k H D) (hm : Fourier q (-1) σ c k J E)
    (hr : Reflection α β p r H J D E) (hk : RadialTail k α β)
    (hg : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ C * (n : ℝ) ^ (M + 1/2)) :
    FoldPairs.rayData (fun i => c (i+1)) α β :=
  assemble hq hp hm hr hk (summable_of_power q 1 σ (s := ↑(M+2)) hg
    (by rw [Complex.ofReal_re]; linarith)) (weight q 1 σ c)

/-- W columns `ρ i` at frequency `σ(i+1)`; the half-powers cancel. -/
theorem rayData_W {ρ : ℕ → ℂ} {M : ℝ} (hq : 0 < q)
    (hp : Fourier q 1 σ (ofW ρ) k H D) (hm : Fourier q (-1) σ (ofW ρ) k J E)
    (hr : Reflection α β p r H J D E) (hk : RadialTail k α β)
    (hg : ∃ C : ℝ, ∀ i : ℕ, ‖ρ i‖ ≤ C * ((i+1 : ℕ) : ℝ) ^ M) :
    FoldPairs.rayData ρ α β := by
  have he := LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (powerW q 1 σ hg)
  have hs : LSeriesSummable (a q 1 σ (ofW ρ)) ↑(M+2) := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    apply he.trans_lt
    rw [Complex.ofReal_re, ← EReal.coe_one, ← EReal.coe_add]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  exact assemble hq hp hm hr hk hs (weightW q 1 σ ρ)

/-- Two combinations for the `RaysRoot051` variant. In particular the minus
normal row is *minus* the reflected combination. -/
theorem compressed {s : ℂ} (hq : 0 < q)
    (hp : Fourier q 1 σ c k H D) (hm : Fourier q (-1) σ c k J E)
    (hr : Reflection α β p r H J D E) (hk : RadialTail k α β)
    (hs : LSeriesSummable (a q 1 σ c) s) :
    ∃ I V : ℝ → ℂ, AnalyticOnNhd ℝ I univ ∧ AnalyticOnNhd ℝ V univ ∧
      ∀ᶠ x : ℝ in atTop,
        I x + remainder α β p r x = base q x * G α β x * LSeries (a q 1 σ c) x ∧
        V x = base q x * (2 * G α β (x+1)) * LSeries (a q 1 σ c) x ∧
        I (-x) + remainder α β p r x = base q x * G α β x * LSeries (a q (-1) σ c) x ∧
        -V (-x) = base q x * (2 * G α β (x+1)) * LSeries (a q (-1) σ c) x := by
  obtain ⟨hi,hj,hd,he,form⟩ := transforms hq hp hm hr hk hs
  have neg (x : ℝ) : AnalyticAt ℝ (fun y : ℝ => -y) x := analyticAt_id.neg
  refine ⟨fun x => high H x + high J (-x), fun x => high D x - high E (-x),
    fun x _ => (hi x trivial).fun_add ((hj (-x) trivial).comp (neg x)),
    fun x _ => (hd x trivial).fun_sub ((he (-x) trivial).comp (neg x)), ?_⟩
  filter_upwards [form] with x h
  exact ⟨h.1,h.2.1,by rw [neg_neg, add_comm (high H (-x)), h.2.2.1],
    by rw [neg_neg, neg_sub, h.2.2.2]⟩

/-- At `σ²=1` the factor `σ t/(i q)` converts the horizontal derivative
series to the normalized real-ray multiplier. The sign of the ray is irrelevant. -/
def normal (q : ℕ) (σ : ℝ) (X : ℝ → ℂ) (t : ℝ) : ℂ :=
  (σ : ℂ) * t / (Complex.I * q) * X t

theorem Fourier.of_horizontal {ε : ℝ} {X : ℝ → ℂ} (hσ : σ ^ 2 = 1)
    (hv : ∀ t : ℝ, 0 < t → HasSum (fun i : ℕ => mode q ε σ c k (i+1) t) (H t))
    (hd : ∀ t : ℝ, 0 < t → HasSum (fun i : ℕ =>
      (2 * Real.pi * Complex.I * σ * (↑(i+1 : ℕ) : ℂ)) * mode q ε σ c k (i+1) t) (X t)) :
    Fourier q ε σ c k H (normal q σ X) := by
  refine ⟨hv, fun t ht => ?_⟩
  refine ((hd t ht).mul_left ((σ : ℂ) * t / (Complex.I * q))).congr_fun fun i => ?_
  have hc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hu : (σ : ℂ) ^ 2 * (Complex.I * Complex.I⁻¹) = 1 := by
    rw [hc, mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
  unfold arg
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_natCast]
  simp only [div_eq_mul_inv, mul_inv_rev]
  linear_combination -(2 * (Real.pi : ℂ) * (↑(i+1 : ℕ) : ℂ) * t * (q : ℂ)⁻¹ *
    mode q ε σ c k (i+1) t) * hu

end Assemble

/-! Optional chart-level entry point. Frequencies in the value expansion,
the two horizontal expansions, and the eventual Dirichlet sums use the same
`c`. The chart powers and the ray powers need not have the same coefficients. -/
open scoped UpperHalfPlane
open Topology
section Chart
variable {q : ℕ} {σ : ℝ} {α β p r : ℂ} {c : ℕ → ℂ} {k : ℝ → ℂ} {w X : ℍ → ℂ}

def chartKernel (σ : ℝ) (k : ℝ → ℂ) (v : ℍ) (n : ℕ) : ℂ :=
  (Real.sqrt v.im : ℂ) * k (2 * Real.pi * n * v.im) *
    Complex.exp (↑(2 * Real.pi * (σ * n * v.re) : ℝ) * Complex.I)

def line (hq : 0 < q) (ε t : ℝ) (ht : 0 < t) : ℍ :=
  ⟨⟨ε/q, t/q⟩, div_pos ht (Nat.cast_pos.mpr hq)⟩

def along (hq : 0 < q) (ε : ℝ) (w : ℍ → ℂ) (t : ℝ) : ℂ :=
  if ht : 0 < t then w (line hq ε t ht) else 0

def Chart (σ : ℝ) (c : ℕ → ℂ) (k : ℝ → ℂ) (α β p r : ℂ) (w : ℍ → ℂ) : Prop :=
  ∀ v : ℍ, HasSum (fun i : ℕ => c (i+1) * chartKernel σ k v (i+1)) (w v - dc α β p r v.im)

/-- The ordinary horizontal series is needed only on the two rays. -/
def Horizontal (hq : 0 < q) (ε σ : ℝ) (c : ℕ → ℂ) (k : ℝ → ℂ) (X : ℍ → ℂ) : Prop :=
  ∀ (t : ℝ) (ht : 0 < t), HasSum (fun i : ℕ =>
    (2 * Real.pi * Complex.I * σ * (↑(i+1 : ℕ) : ℂ)) *
      (c (i+1) * chartKernel σ k (line hq ε t ht) (i+1))) (X (line hq ε t ht))

/-- Before normalizing the horizontal derivative: R.2, at `Z₋(t)`. -/
def Inversion (hq : 0 < q) (w X : ℍ → ℂ) : Prop := ∀ (t : ℝ) (ht : 0 < t),
  w (line hq (-1) t ht) = w (line hq 1 t⁻¹ (inv_pos.mpr ht)) ∧
  (t : ℂ)^2 * X (line hq (-1) t ht) = -X (line hq 1 t⁻¹ (inv_pos.mpr ht))

def subDC (hq : 0 < q) (ε : ℝ) (w : ℍ → ℂ) (α β p r : ℂ) (t : ℝ) : ℂ :=
  along hq ε w t - dc α β p r (t/q)

def rayCoeff (q : ℕ) (α p : ℂ) : ℂ := p * (↑((q : ℝ)⁻¹) : ℂ) ^ α

theorem dc_scale (q : ℕ) (α β p r : ℂ) {t : ℝ} (ht : 0 < t) :
    dc α β p r (t/q) = dc α β (rayCoeff q α p) (rayCoeff q β r) t := by
  unfold dc rayCoeff
  rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ht.le (by positivity),
    Complex.mul_cpow_ofReal_nonneg ht.le (by positivity)]
  ring

theorem chart_mode (hq : 0 < q) (ε σ : ℝ) (c : ℕ → ℂ) (k : ℝ → ℂ) (n : ℕ)
    {t : ℝ} (ht : 0 < t) : c n * chartKernel σ k (line hq ε t ht) n = mode q ε σ c k n t := by
  unfold chartKernel mode arg phase
  rw [show (line hq ε t ht).im = t / q by rfl, show (line hq ε t ht).re = ε / q by rfl,
    show 2 * Real.pi * n * (t/q) = 2 * Real.pi * n * t / q by ring,
    show σ * n * (ε/q) = ε * σ * n / q by ring]
  ring

theorem Chart.fourier (h : Chart σ c k α β p r w) {hq : 0 < q} {ε : ℝ}
    (hσ : σ ^ 2 = 1) (hd : Horizontal hq ε σ c k X) :
    Fourier q ε σ c k (subDC hq ε w α β p r) (normal q σ (along hq ε X)) := by
  apply Fourier.of_horizontal hσ
  · intro t ht
    rw [subDC, along, dite_eq_left ht]
    exact (h (line hq ε t ht)).congr_fun fun i => (chart_mode hq ε σ c k (i+1) ht).symm
  · intro t ht
    rw [along, dite_eq_left ht]
    exact (hd t ht).congr_fun fun i => by rw [chart_mode]

theorem Inversion.reflection {hq : 0 < q} (h : Inversion hq w X) (σ : ℝ) (α β p r : ℂ) :
    Reflection α β (rayCoeff q α p) (rayCoeff q β r)
      (subDC hq 1 w α β p r) (subDC hq (-1) w α β p r)
      (normal q σ (along hq 1 X)) (normal q σ (along hq (-1) X)) := by
  apply Reflection.symm
  constructor
  · intro t ht
    have hi := inv_pos.mpr ht
    simp only [subDC, along, dite_eq_left ht, dite_eq_left hi, dc_scale q α β p r ht,
      dc_scale q α β p r hi, sub_add_cancel, (h t ht).1]
  · intro t ht
    have hi := inv_pos.mpr ht
    have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have e : X (line hq 1 t⁻¹ hi) = -((t : ℂ)^2 * X (line hq (-1) t ht)) := by
      rw [(h t ht).2, neg_neg]
    simp only [normal, along, dite_eq_left ht, dite_eq_left hi, Complex.ofReal_inv, e]
    simp only [div_eq_mul_inv]
    linear_combination -((σ : ℂ) * t * (Complex.I * q)⁻¹ * X (line hq (-1) t ht)) *
      (mul_inv_cancel₀ hn)

/-- The original unshifted chart row is accepted by the existing `rayData`.
No full Mellin integral, high-end analyticity or twisted identity is input. -/
theorem Chart.rayData (h : Chart σ c k α β p r w) {hq : 0 < q} {s : ℂ}
    (hσ : σ ^ 2 = 1) (hp : Horizontal hq 1 σ c k X) (hm : Horizontal hq (-1) σ c k X)
    (hr : Inversion hq w X) (hk : RadialTail k α β) (hs : LSeriesSummable (a q 1 σ c) s) :
    FoldPairs.rayData (fun i => c (i+1)) α β :=
  assemble hq (h.fourier hσ hp) (h.fourier hσ hm) (hr.reflection σ α β p r) hk hs (weight q 1 σ c)

/-- Retain the same chart while passing to the plus twist expected in `RaysRoot051`.
The multiplier is inverted, never a possibly vanishing Fourier coefficient. -/
theorem Chart.partial (h : Chart σ c k α β p r w) (q : ℕ) :
    ∃ K : ℍ → ℕ → ℂ, ∀ v : ℍ, Tendsto (fun m : ℕ =>
      ∑ i ∈ Finset.range m, a q 1 σ c (i+1) * K v i) atTop (𝓝 (w v - dc α β p r v.im)) := by
  choose b hb he using weight q 1 σ c
  refine ⟨fun v i => chartKernel σ k v (i+1) / b i, fun v => ?_⟩
  apply HasSum.tendsto_sum_nat
  refine (h v).congr_fun fun i => ?_
  rw [he i]
  have hn := hb i
  field_simp

open scoped MatrixGroups
open GoldbachBelowTwo.V7Port.Spectral

/-- Literal `oneSided` for the existing separation argument, without a
second chart expansion or any premise about the four Mellin identities. -/
theorem Chart.oneSided (h : Chart σ c k α β p r w) {hq : 0 < q} {s : ℂ}
    (hσ : σ ^ 2 = 1) (hp : Horizontal hq 1 σ c k X) (hm : Horizontal hq (-1) σ c k X)
    (hr : Inversion hq w X) (hk : RadialTail k α β) (hs : LSeriesSummable (a q 1 σ c) s)
    (ha : 0 < α.re) (hb : 0 < β.re)
    (inv : ∀ g : SL2R, InGamma0 q g → ∀ v : ℍ, w (g • v) = w v) :
    FoldPairs.oneSided q w :=
  ⟨inv, α, β, p, r, fun i => c (i+1), fun v i => chartKernel σ k v (i+1),
    ha, hb, h.rayData hσ hp hm hr hk hs, h⟩

end Chart
end GoldbachBelowTwo.Hydra051.FoldPairs.RaySum
