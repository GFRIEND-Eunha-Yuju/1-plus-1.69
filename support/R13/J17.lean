import Review12
import I14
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace J17
open Z216.Fold.Print.T17.LocalJ (coeff)
open BesselPort214.Ord.T17Paper (imag_step series_abs formula formula_zero extend_J)
variable {x t : ℝ} {w : ℂ}

/-- A fixed Lipschitz constant on the disk of orders of modulus at most two. -/
theorem invGamma_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖w‖ ≤ 2 →
    ‖(Complex.Gamma (w + 1))⁻¹ - 1‖ ≤ C * ‖w‖ := by
  have hd := Complex.differentiable_one_div_Gamma
  obtain ⟨C, hC⟩ := (isCompact_closedBall (1 : ℂ) 2).exists_bound_of_continuousOn
    hd.deriv.continuous.continuousOn
  have h1 : (1 : ℂ) ∈ Metric.closedBall (1 : ℂ) 2 := by simp
  refine ⟨C, (norm_nonneg _).trans (hC _ h1), ?_⟩
  intro w hw
  have h2 : w + 1 ∈ Metric.closedBall (1 : ℂ) 2 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  simpa using (convex_closedBall (1 : ℂ) (2 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hd z) hC h1 h2

/-- Cancel the two zeroth coefficients before summing. -/
theorem leading_diff (hx : 0 < x) (hw : w.re = 0) :
    ‖coeff 0 w x - coeff 0 0 x‖ ≤
      ‖(Complex.Gamma (w + 1))⁻¹ - 1‖ + |Real.log (x/2)| * ‖w‖ := by
  let a : ℂ := ((x/2 : ℝ) : ℂ) ^ w
  have ha : ‖a‖ = 1 := by
    simp only [a, Complex.norm_cpow_eq_rpow_re_of_pos (half_pos hx), hw, Real.rpow_zero]
  have hp : ‖a - 1‖ ≤ |Real.log (x/2)| * ‖w‖ := by
    have he : Complex.I * ((Real.log (x/2) * w.im : ℝ) : ℂ) =
        Complex.log ((x/2 : ℝ) : ℂ) * w := by
      rw [Complex.ofReal_mul, Complex.ofReal_log (half_pos hx).le]
      have hwi := Complex.re_add_im w
      rw [hw, Complex.ofReal_zero, zero_add] at hwi
      calc
        _ = Complex.log ((x/2 : ℝ) : ℂ) * (↑w.im * Complex.I) := by ring
        _ = _ := by rw [hwi]
    unfold a
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (half_pos hx).ne'), ← he]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _)
  simp only [LocalJ.coeff, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, mul_zero,
    zero_add, pow_zero, one_mul, Complex.cpow_zero, Complex.Gamma_one, div_one]
  rw [div_eq_mul_inv]
  change ‖a * _ - 1‖ ≤ _
  rw [show a * (Complex.Gamma (w + 1))⁻¹ - 1 =
    a * ((Complex.Gamma (w + 1))⁻¹ - 1) + (a - 1) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ hp)
  rw [norm_mul, ha, one_mul]

/-- The perturbation of the recurrence is paid at the *next* zero-order term. -/
theorem diff_step (hx : 0 < x) (hx' : x ≤ 1) (hw : w.re = 0) (k : ℕ) :
    ‖coeff (k + 1) w x - coeff (k + 1) 0 x‖ ≤
      1 / 4 * ‖coeff k w x - coeff k 0 x‖ + ‖w‖ * ‖coeff (k + 1) 0 x‖ := by
  have hn : 1 ≤ ‖(k : ℂ) + w + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp [hw]
  have hk : 1 ≤ ‖(k : ℂ) + 1‖ := by
    rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
    simp
  have hn0 := norm_pos_iff.mp (zero_lt_one.trans_le hn)
  have hk0 := norm_pos_iff.mp (zero_lt_one.trans_le hk)
  have he : (coeff (k+1) w x - coeff (k+1) 0 x) * ((k : ℂ) + w + 1) =
      (coeff k w x - coeff k 0 x) * -((x / 2 : ℝ) : ℂ)^2 / ((k : ℂ) + 1) -
        w * coeff (k+1) 0 x := by
    rw [imag_step k hx hw, imag_step k hx (w := 0) rfl, add_zero]
    field_simp
    ring
  refine le_trans (le_mul_of_one_le_right (norm_nonneg _) hn) ?_
  rw [← norm_mul, he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_mul _ _).le)
  rw [norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (half_pos hx).le, mul_comm (1 / 4 : ℝ)]
  exact (div_le_self (by positivity) hk).trans
    (mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _))


/-- Lipschitz estimate after summing the order-differences, with the full phase cost explicit. -/
theorem series_diff (hx : 0 < x) (hx' : x ≤ 1) (hw : w.re = 0) :
    ‖besselJ w x - besselJ 0 x‖ ≤
      4 / 3 * (‖(Complex.Gamma (w + 1))⁻¹ - 1‖ + |Real.log (x/2)| * ‖w‖) +
        4 / 9 * ‖w‖ := by
  have hw' := (series_abs hx hw).of_norm
  have hs := series_abs hx (w := 0) rfl
  have hs' := (summable_nat_add_iff 1).mpr hs
  have hz := hs'.tsum_le_tsum (I12.coeff_step hx hx' (w := 0) rfl) (hs.mul_left (1/4 : ℝ))
  rw [hs.tsum_mul_left, hs.tsum_eq_zero_add, I12.coeff_zero_norm hx (w := 0) rfl] at hz
  simp only [zero_add, Complex.Gamma_one, norm_one, div_one] at hz
  have hz' : ∑' k, ‖coeff (k+1) 0 x‖ ≤ 1/3 := by linarith only [hz]
  have hd := (hw'.sub hs.of_norm).norm
  have hd' := (summable_nat_add_iff 1).mpr hd
  have h := hd'.tsum_le_tsum (diff_step hx hx' hw)
    ((hd.mul_left (1/4 : ℝ)).add (hs'.mul_left ‖w‖))
  rw [(hd.mul_left (1/4 : ℝ)).tsum_add (hs'.mul_left ‖w‖), hd.tsum_mul_left,
    hs'.tsum_mul_left, hd.tsum_eq_zero_add] at h
  change ‖(∑' k, coeff k w x) - ∑' k, coeff k 0 x‖ ≤ _
  rw [← hw'.tsum_sub hs.of_norm]
  refine (norm_tsum_le_tsum_norm hd).trans ?_
  rw [hd.tsum_eq_zero_add]
  linarith only [h, leading_diff hx hw, mul_le_mul_of_nonneg_left hz' (norm_nonneg w)]

theorem pair_diff (hx : 0 < x) (hx' : x ≤ 1) (ht : 0 < t)
    {C : ℝ} (hC : ‖(Complex.Gamma (2 * Complex.I * t + 1))⁻¹ - 1‖ ≤ C * (2*t)) :
    ‖besselJ (2 * Complex.I * t) x - besselJ (-(2 * Complex.I * t)) x‖ ≤
      (16/3 * (C + |Real.log (x/2)|) + 16/9) * t := by
  have hh := series_diff hx hx' (w := 2 * Complex.I * t) (by simp)
  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_of_nonneg ht.le] at hh
  have he : ‖besselJ 0 x - besselJ (-(2 * Complex.I * t)) x‖ =
      ‖besselJ (2 * Complex.I * t) x - besselJ 0 x‖ := by
    rw [norm_sub_rev, ← Complex.norm_conj (besselJ (2 * Complex.I * t) x - besselJ 0 x),
      map_sub, T24Projection.conj_J hx, T24Projection.conj_J hx, map_mul, map_mul,
      map_ofNat, Complex.conj_I, Complex.conj_ofReal, map_zero, mul_neg, neg_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (besselJ 0 x) _).trans ?_
  rw [he]
  linarith only [hh, hC]

/-- Uniform in both parameters after the sinh normalization. -/
theorem kernel_small : ∃ C : ℝ, 0 ≤ C ∧ ∀ x t : ℝ, 0 < x → x ≤ 1 → 0 < t → t ≤ 1 →
    ‖Green75.J t x‖ ≤ 32/3 * (C + |Real.log (x/2)|) + 32/9 := by
  obtain ⟨C,hC,hg⟩ := invGamma_lip
  refine ⟨C,hC,?_⟩
  intro x t hx hx' ht ht'
  have hw : ‖2 * Complex.I * t‖ = 2*t := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg ht.le]
  have h := hg (2 * Complex.I * t) (by rw [hw]; linarith)
  rw [hw] at h
  have hs : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr (by positivity)
  unfold Green75.J
  rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat,
    ← Complex.ofReal_mul, ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_of_nonneg hs.le]
  refine (mul_le_mul_of_nonneg_left (pair_diff hx hx' ht h) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (Real.self_le_sinh_iff.mpr (show 0 ≤ Real.pi * t by positivity)) (by positivity))
  ring


variable {X Y : ℝ} {f : ℝ → ℂ}

/-- Transfer a pointwise J estimate on the support to the exact T17 formula. -/
theorem formula_of_pointwise (hX : 0 < X)
    (hf : BesselPort214.Ord.T17Paper.Test X Y f) {A : ℝ}
    (hA : ∀ x ∈ Icc X (8*X), ‖Green75.J t x‖ ≤ A) :
    ‖formula 0 false f t‖ ≤ A * Real.log 8 := by
  have h8 : X ≤ 8 * X := by linarith
  have hi : IntegrableOn (fun x : ℝ ↦ A * x⁻¹) (Icc X (8 * X)) := by
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun x hx ↦ (hX.trans_le hx.1).ne')
  rw [formula_zero]
  change ‖tildeJ f t‖ ≤ _
  rw [← extend_J f, ← Green75.applyJ, Green75.applyKernel]
  have hg := hf.extend24 hX
  have hs : Icc X (8 * X) ⊆ Ioi (0 : ℝ) := fun _ hx ↦ hX.trans_le hx.1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs (by
    intro x hx
    have hz : BesselPort214.Ord.T17Paper.extend f x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx.2 (hg.2.2.1 h))
    simp [hz])]
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hx0 := hX.trans_le hx.1
    have hg1 : ‖BesselPort214.Ord.T17Paper.extend f x‖ ≤ 1 := by
      simpa using hg.2.2.2 0 (by decide) x hx0
    rw [norm_div, norm_mul, Complex.norm_of_nonneg hx0.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (norm_nonneg _) hg1).trans (hA x hx)) (inv_nonneg.mpr hx0.le)
  · rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h8,
      integral_inv_of_pos hX (hX.trans_le h8), mul_div_cancel_right₀ _ hX.ne']

/-- In the complementary range no cancellation is required. -/
theorem kernel_large (hx : 0 < x) (hx' : x ≤ 1) (ht : 1 ≤ t) :
    ‖Green75.J t x‖ ≤ 16 := by
  have ht0 : 0 < t := by linarith
  have hs : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr (by positivity)
  have h := (I12.individual hx hx' ht0).2
  unfold Green75.J
  rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat,
    ← Complex.ofReal_mul, ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_of_nonneg hs.le]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)) ?_
  rw [I12.norm_neg hx, ← two_mul, ← mul_assoc, show 2 * Real.pi * 1 /
    Real.sinh (Real.pi * t) * 2 = 4 * Real.pi / Real.sinh (Real.pi * t) by ring]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    ((I12.scale_bound ht).trans (div_le_self (by norm_num) (Real.one_le_sqrt.mpr ht)))
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))

/-- A single constant independent of t, x, Y.  The lower support cutoff can be
relaxed from X to the scale Y occurring in the printed weight. -/
theorem kernel_unit : ∃ M : ℝ, 0 ≤ M ∧ ∀ Y x t : ℝ, 0 < Y → Y ≤ x → x ≤ 1 → 0 < t →
    ‖Green75.J t x‖ ≤ M * ((1 + |Real.log Y|) / (1 + Y)) := by
  obtain ⟨C,hC,hk⟩ := kernel_small
  refine ⟨2 * (16 + 32/3*C), by positivity, ?_⟩
  intro Y x t hy hyx hx' ht
  have hx := hy.trans_le hyx
  have hl : |Real.log (x/2)| ≤ |Real.log Y| + 1 := by
    rw [abs_of_nonpos (Real.log_nonpos (by positivity) (by linarith : x/2 ≤ 1)),
        Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    linarith only [Real.log_le_log hy hyx, neg_le_abs (Real.log Y),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h0 := abs_nonneg (Real.log Y)
  refine le_trans (b := (16 + 32/3*C) * (1 + |Real.log Y|)) ?_ ?_
  · rcases le_total t 1 with ht' | ht'
    · refine (hk x t hx hx' ht ht').trans ?_
      nlinarith only [hl, h0, mul_nonneg hC h0]
    · exact (kernel_large hx hx' ht').trans (by nlinarith only [hC, h0, mul_nonneg hC h0])
  · rw [mul_div_assoc', le_div_iff₀ (by positivity : 0 < 1 + Y)]
    calc
      _ ≤ (16 + 32/3*C) * (1 + |Real.log Y|) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

/-- Printed (2), same sign, for the full range t > 0 whenever the test is
supported inside the unit interval. No separation constant beyond Y ≤ X. -/
theorem formula_unit : ∃ M : ℝ, 1 ≤ M ∧ ∀ X Y : ℝ, 0 < Y → Y ≤ X → 8 * X ≤ 1 →
    ∀ f : ℝ → ℂ, BesselPort214.Ord.T17Paper.Test X Y f →
    ∀ t : ℝ, 0 < t → ‖formula 0 false f t‖ ≤ M * ((1 + |Real.log Y|) / (1 + Y)) := by
  obtain ⟨M,_,hm⟩ := kernel_unit
  refine ⟨max 1 (M * Real.log 8), le_max_left _ _, ?_⟩
  intro X Y hy hxy hX f hf t ht
  refine (formula_of_pointwise (hy.trans_le hxy) hf (t := t)
    (fun x hx ↦ hm Y x t hy (hxy.trans hx.1) (hx.2.trans hX) ht)).trans ?_
  rw [mul_right_comm M]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)


/-- From the value bound on a fixed interval, recover a bound on the Euler
derivative at its right endpoint. Subtracting the logarithmic tangent
avoids losing the cancellation in the order-difference. -/
theorem endpoint {V W : ℝ → ℂ} {A : ℝ} (hA : 0 ≤ A) (ht : 0 < t) (ht' : t ≤ 1)
    (he : ∀ y, 0 < y → R75.Equation 1 t y V W)
    (hv : ∀ y ∈ Icc (1/2 : ℝ) 1, ‖V y‖ ≤ A) : ‖W 1‖ ≤ 14*A := by
  have hp (y : ℝ) (hy : y ∈ Icc (1/2 : ℝ) 1) : 0 < y := by linarith [hy.1]
  have h1 : (1 : ℝ) ∈ Icc (1/2 : ℝ) 1 := by constructor <;> norm_num
  have ha : (1/2 : ℝ) ∈ Icc (1/2 : ℝ) 1 := by constructor <;> norm_num
  have hw (y : ℝ) (hy : y ∈ Icc (1/2 : ℝ) 1) : ‖deriv W y‖ ≤ 10*A := by
    have hy0 := hp y hy
    rw [(he y hy0).2.deriv, norm_div, norm_mul, norm_neg, R75.pole, one_mul,
      Complex.norm_of_nonneg (by positivity : 0 ≤ 4*t^2 + y^2),
      Complex.norm_of_nonneg hy0.le, div_le_iff₀ hy0]
    refine (mul_le_mul_of_nonneg_left (hv y hy) (by positivity)).trans ?_
    rw [mul_right_comm 10]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hy.1,hy.2]) hA
  have hdiff (y : ℝ) (hy : y ∈ Icc (1/2 : ℝ) 1) : ‖W y - W 1‖ ≤ 5*A := by
    refine ((convex_Icc (1/2 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (he z (hp z hz)).2.differentiableAt) hw h1 hy).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hy.2)]
    nlinarith [hy.1]
  let L := fun y : ℝ => V y - Real.log y • W 1
  have hd (y : ℝ) (hy : y ∈ Icc (1/2 : ℝ) 1) :
      HasDerivAt L ((W y - W 1) / (y : ℂ)) y := by
    have hy0 := hp y hy
    have h := (he y hy0).1.sub ((Real.hasDerivAt_log hy0.ne').smul_const (W 1))
    rw [Complex.real_smul, Complex.ofReal_inv, mul_comm _ (W 1), ← div_eq_mul_inv,
      ← sub_div] at h
    exact h
  have hl (y : ℝ) (hy : y ∈ Icc (1/2 : ℝ) 1) : ‖deriv L y‖ ≤ 10*A := by
    have hy0 := hp y hy
    rw [(hd y hy).deriv, norm_div, Complex.norm_of_nonneg hy0.le, div_le_iff₀ hy0]
    exact (hdiff y hy).trans (by nlinarith [hy.1])
  have hl' := (convex_Icc (1/2 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hd z hz).differentiableAt) hl h1 ha
  simp only [L, Real.log_one, zero_smul, sub_zero] at hl'
  rw [show ‖(1/2 : ℝ) - 1‖ = 1/2 by norm_num] at hl'
  have hb := norm_sub_le (V (1/2) - V 1) (V (1/2) - Real.log (1/2) • W 1 - V 1)
  rw [show (V (1/2) - V 1) - (V (1/2) - Real.log (1/2) • W 1 - V 1) =
    Real.log (1/2) • W 1 by abel, norm_smul, Real.norm_eq_abs] at hb
  have hlog : 1/2 ≤ |Real.log (1/2)| := by
    linarith [neg_le_abs (Real.log (1/2)), Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [hl', hb, hv 1 h1, hv _ ha, norm_sub_le (V (1/2)) (V 1),
    mul_le_mul_of_nonneg_right hlog (norm_nonneg (W 1))]


/-- Propagation from the unit interval by the R12 Sonin energy, now on the
normalized pair itself. The second estimate bounds its ordinary derivative. -/
theorem ray_small : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∃ W : ℝ → ℂ, (∀ y, 0 < y → R75.Equation 1 t y (Green75.J t) W) ∧
      ∀ x : ℝ, 1 ≤ x → ‖Green75.J t x‖ ≤ B ∧ ‖W x‖ ≤ B * x := by
  obtain ⟨M,hM,hm⟩ := kernel_unit
  let A := M * ((1 + |Real.log (1/2)|) / (1 + 1/2))
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨32*A, by positivity, ?_⟩
  intro t ht ht'
  obtain ⟨W, he⟩ := JEquation75.equation t
  have hv (y : ℝ) (hy : y ∈ Icc (1/2 : ℝ) 1) : ‖Green75.J t y‖ ≤ A :=
    hm _ y t (by norm_num : (0:ℝ) < 1/2) hy.1 hy.2 ht
  have hw := endpoint hA ht ht' he hv
  have hv1 := hv 1 (by constructor <;> norm_num)
  refine ⟨W,he,?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have h := I12.energy_anti he (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr hx0) hx
  unfold I12.energy at h
  have hb : ‖Green75.J t x‖^2 + ‖W x‖^2 / (4*t^2+x^2) ≤ 197*A^2 := by
    refine h.trans ?_
    have hdiv := div_le_self (sq_nonneg ‖W 1‖)
      (show (1:ℝ) ≤ 4*t^2 + (1:ℝ)^2 by nlinarith)
    nlinarith only [hdiv, pow_le_pow_left₀ (norm_nonneg _) hw 2,
      pow_le_pow_left₀ (norm_nonneg _) hv1 2]
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith only [hb, sq_nonneg A, show 0 ≤ ‖W x‖^2 / (4*t^2+x^2) by positivity]
  · have hw2 : ‖W x‖^2 / (4*t^2+x^2) ≤ 197*A^2 :=
      (le_add_of_nonneg_left (sq_nonneg _)).trans hb
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    refine ((div_le_iff₀ (by positivity : 0 < 4*t^2+x^2)).mp hw2).trans ?_
    refine (mul_le_mul_of_nonneg_left (show 4*t^2+x^2 ≤ 5*x^2 by nlinarith)
      (by positivity : 0 ≤ 197*A^2)).trans ?_
    nlinarith only [mul_nonneg (sq_nonneg A) (sq_nonneg x)]

/-- Printed (2) for all support scales at small spectral parameter and Y ≤ 1. -/
theorem formula_small : ∃ M : ℝ, 1 ≤ M ∧ ∀ X Y : ℝ, 0 < Y → Y ≤ X → Y ≤ 1 →
    ∀ f : ℝ → ℂ, BesselPort214.Ord.T17Paper.Test X Y f →
    ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖formula 0 false f t‖ ≤ M * ((1 + |Real.log Y|) / (1 + Y)) := by
  obtain ⟨M,hM,hm⟩ := kernel_unit
  obtain ⟨B,hB,hb⟩ := ray_small
  let D := max M (2*B)
  have hD : 0 ≤ D := hM.trans (le_max_left _ _)
  refine ⟨max 1 (D * Real.log 8), le_max_left _ _, ?_⟩
  intro X Y hy hxy hy' f hf t ht ht'
  obtain ⟨W,_,hw⟩ := hb t ht ht'
  have hk (x : ℝ) (hx : x ∈ Icc X (8*X)) :
      ‖Green75.J t x‖ ≤ D * ((1 + |Real.log Y|) / (1 + Y)) := by
    rcases le_total x 1 with hx' | hx'
    · exact (hm Y x t hy (hxy.trans hx.1) hx' ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · refine (hw x hx').1.trans ?_
      have hq : 1/2 ≤ (1 + |Real.log Y|) / (1 + Y) := by
        rw [le_div_iff₀ (by positivity : 0 < 1 + Y)]
        linarith [abs_nonneg (Real.log Y)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hq hD)
      linarith [show 2*B ≤ D from le_max_right _ _]
  refine (formula_of_pointwise (hy.trans_le hxy) hf hk).trans ?_
  rw [mul_right_comm D]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)


open R75 (pole h0 h1)
theorem once {V W g : ℝ → ℂ} {B : ℝ} (hb : 0 ≤ B) (hy : 0 < Y) (hyx : Y ≤ X)
    (hg : Test24 X Y g) (he : ∀ y, 0 < y → R75.Equation 1 t y V W)
    (hw : ∀ y, X ≤ y → ‖W y‖ ≤ B*y) :
    ‖Green75.applyKernel V g‖ ≤ 21*B/Y := by
  have hx := hy.trans_le hyx
  have hab : X ≤ 8*X := by linarith
  have dg : Differentiable ℝ g := hg.1.differentiable (by simp)
  have cv : Continuous (deriv g) := by
    simpa using hg.1.continuous_iteratedDeriv 1 (by simp)
  have np (x : ℝ) (hp : 0 < x) : 0 < pole 1 t x := by unfold pole; positivity
  let F := fun x : ℝ => W x * (g x * (h0 1 t x : ℂ))
  let G := fun x : ℝ => W x * (deriv g x * (h0 1 t x : ℂ) + g x * ((h1 1 t x / x : ℝ) : ℂ))
  have ider (x : ℝ) (h : x ∈ uIcc X (8*X)) :
      HasDerivAt F (G x - V x * g x / (x:ℂ)) x := by
    rw [uIcc_of_le hab] at h
    have hp := hx.trans_le h.1
    have da := (R75.recip_deriv hp.ne' (np x hp).ne').1
    have hh := (he x hp).2.mul ((dg x).hasDerivAt.mul da.ofReal_comp)
    have hx' := Complex.ofReal_ne_zero.mpr hp.ne'
    have hp' := Complex.ofReal_ne_zero.mpr (np x hp).ne'
    convert hh using 1
    · simp only [G, Pi.mul_apply, h0, Complex.ofReal_div, Complex.ofReal_one]
      field_simp
      ring
  have i1 : IntervalIntegrable (fun x : ℝ => V x * g x / (x:ℂ)) volume X (8*X) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro x h
    have cV := (he x (hx.trans_le h.1)).1.continuousAt
    have nzx := Complex.ofReal_ne_zero.mpr (hx.trans_le h.1).ne'
    apply ContinuousAt.continuousWithinAt
    have cg := hg.1.continuous.continuousAt (x := x)
    fun_prop (disch := assumption)
  have i2 : IntervalIntegrable G volume X (8*X) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro x h
    have hp := hx.trans_le h.1
    have cW := (he x hp).2.continuousAt
    have da := R75.recip_deriv hp.ne' (np x hp).ne'
    have c0 := da.1.continuousAt
    have c1 := da.2.continuousAt
    have cg := hg.1.continuous
    have nz := hp.ne'
    apply ContinuousAt.continuousWithinAt
    unfold G
    fun_prop (disch := assumption)
  have eq : Green75.applyKernel V g = ∫ x in X..8*X, G x := by
    rw [Green75.applyKernel, R75.restrict_test hx hg.1.continuous hg.2.2.1]
    symm
    rw [← sub_eq_zero, ← intervalIntegral.integral_sub i2 i1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt ider (i2.sub i1)]
    obtain ⟨a,b⟩ := R75.ends hg.1.continuous hg.2.2.1
    simp [F,a,b]
  rw [eq]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3*B/(X*Y)) ?_).trans_eq ?_
  · intro x h
    rw [uIoc_of_le hab] at h
    have hp := hx.trans h.1
    have hy' := hyx.trans h.1.le
    have pp := np x hp
    have p : x^2 ≤ pole 1 t x := by unfold pole; nlinarith
    have q : 0 ≤ R75.slope 1 t x := by unfold R75.slope; positivity
    have r : R75.slope 1 t x ≤ 2 := by
      unfold R75.slope
      rw [div_le_iff₀ pp]
      linarith
    have hg0 : ‖g x‖ ≤ 1 := by simpa using hg.2.2.2 0 (by decide) x hp
    have hg1 : ‖deriv g x‖ ≤ 1/Y := by simpa using hg.2.2.2 1 (by decide) x hp
    unfold G
    rw [norm_mul]
    refine (mul_le_mul (hw x h.1.le) (norm_add_le _ _) (norm_nonneg _) (by positivity)).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, h0, h1, abs_div, abs_div, abs_div, abs_neg, abs_of_nonneg q,
      abs_of_pos pp, abs_of_pos hp, abs_one]
    refine le_trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hg1 (by positivity))
        (mul_le_mul hg0 (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right r pp.le) hp.le)
          (by positivity) zero_le_one)) (by positivity : 0 ≤ B*x)) ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.1.le hp.le) hb,
      mul_le_mul_of_nonneg_left (mul_le_mul h.1.le hy' hy.le hp.le) hb,
      mul_le_mul_of_nonneg_left p hb]
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    field_simp
    ring


/-- Same sign, printed (2) for every positive t at most one and every support scale. -/
theorem formula_small_t : ∃ M : ℝ, 1 ≤ M ∧ ∀ X Y : ℝ, 0 < Y → Y ≤ X →
    ∀ f : ℝ → ℂ, BesselPort214.Ord.T17Paper.Test X Y f →
    ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖formula 0 false f t‖ ≤ M * ((1 + |Real.log Y|) / (1 + Y)) := by
  obtain ⟨M,hM,hm⟩ := formula_small
  obtain ⟨B,hB,hb⟩ := ray_small
  refine ⟨max M (42*B), hM.trans (le_max_left _ _), ?_⟩
  intro X Y hy hyx f hf t ht ht'
  rcases le_total Y 1 with h | h
  · exact (hm X Y hy hyx h f hf t ht ht').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨W,he,hw⟩ := hb t ht ht'
  rw [formula_zero]
  change ‖tildeJ f t‖ ≤ _
  rw [← extend_J f, ← Green75.applyJ]
  refine (once hB hy hyx (hf.extend24 (hy.trans_le hyx)) he
    (fun x hx => (hw x (h.trans (hyx.trans hx))).2)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hq : 1/(2*Y) ≤ (1+|Real.log Y|)/(1+Y) :=
    div_le_div₀ (by positivity) (by linarith [abs_nonneg (Real.log Y)]) (by positivity) (by linarith)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 42*B))
  ring

#print axioms kernel_small
#print axioms formula_unit
#print axioms ray_small
#print axioms formula_small
#print axioms once
#print axioms formula_small_t
end J17
end R13
end GoldbachBelowTwo.Hydra051.Independent
