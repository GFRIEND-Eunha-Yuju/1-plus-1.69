import EKHolDCT051
import EKHolSubst051

/-! A uniform lower bound for the holomorphic transform at scale `1/2`. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print (holo)
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock

/-- The witness is twice the mass of `η` with respect to `dy/y` on `[1,2]`. -/
theorem holo_lower (η : ℝ → ℝ) (hc : Continuous η) (hp : ∀ y, 0 ≤ η y)
    (he : 0 < η (3/2)) (hs : tsupport η ⊆ Set.Icc (1:ℝ) 2)
    (low : ∀ (m : ℕ) {y : ℝ}, y ∈ Set.Icc (1:ℝ) 2 →
      (1/2:ℝ) * (1/2:ℝ)^m / (m.factorial:ℝ) ≤
        (besselJ (m:ℂ) ((1/2:ℝ)*y) / ((1/2:ℝ):ℂ)^m).re)
    (ub : ∀ (m : ℕ) {x y : ℝ}, 0 < x → x ≤ 1 → y ∈ Set.Icc (1:ℝ) 2 →
      ‖besselJ (m:ℂ) (x*y) / (x:ℂ)^m‖ ≤ Real.exp 1 / (m.factorial:ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : Weights false,
      c * (1/4:ℝ)^(k.val-1) / ((k.val-1).factorial:ℝ) ≤
        ‖holo (fun t => (η (t/(1/2)):ℂ)) k.val‖ := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (1:ℝ) 2)
  let w (y : ℝ) := η y / y
  let A := ∫ y, w y ∂μ
  have hw : ContinuousOn w (Set.Icc (1:ℝ) 2) :=
    hc.continuousOn.div continuousOn_id fun _ hy => (lt_of_lt_of_le zero_lt_one hy.1).ne'
  have hi : Integrable w μ := hw.integrableOn_compact isCompact_Icc
  have hA : 0 < A := by
    change 0 < ∫ y in Set.Icc (1:ℝ) 2, w y
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
    refine intervalIntegral.integral_pos (by norm_num) hw ?_ ?_
    · exact fun y hy => div_nonneg (hp y) (lt_trans zero_lt_one hy.1).le
    · exact ⟨3/2, by norm_num [Set.mem_Icc], div_pos he (by norm_num)⟩
  refine ⟨2*A, mul_pos (by norm_num) hA, ?_⟩
  intro k
  let m := k.val-1
  let J (y : ℝ) := besselJ (m:ℂ) ((1/2:ℝ)*y) / ((1/2:ℝ):ℂ)^m
  let F (y : ℝ) := J y * (w y:ℂ)
  let b := (1/2:ℝ) * (1/2:ℝ)^m / (m.factorial:ℝ)
  have hx : (0:ℝ) < 1/2 := by norm_num
  have hmem : ∀ᵐ y ∂μ, y ∈ Set.Icc (1:ℝ) 2 := ae_restrict_mem measurableSet_Icc
  have hF : Integrable F μ := by
    refine (hi.norm.const_mul (Real.exp 1 / (m.factorial:ℝ))).mono' ?_ ?_
    · have hJ : Measurable J := (measurable_Jnat m (1/2)).div measurable_const
      have hwm : Measurable w := hc.measurable.div measurable_id
      exact (hJ.mul (Complex.continuous_ofReal.measurable.comp hwm)).aestronglyMeasurable
    · filter_upwards [hmem] with y hy
      simp only [F, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (ub m hx (by norm_num) hy) (norm_nonneg _)
  have hint : b*A ≤ ‖∫ y, F y ∂μ‖ := by
    calc
      b*A = ∫ y, b * w y ∂μ := (integral_const_mul b w).symm
      _ ≤ ∫ y, RCLike.re (F y) ∂μ := by
        refine integral_mono_ae (hi.const_mul b) hF.re ?_
        filter_upwards [hmem] with y hy
        change b * w y ≤ (J y * (w y : ℂ)).re
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right (low m hy) (div_nonneg (hp y) (zero_le_one.trans hy.1))
      _ = (∫ y, F y ∂μ).re := integral_re hF
      _ ≤ _ := Complex.re_le_norm _
  have hscl : holo (fun t => (η (t/(1/2)):ℂ)) k.val / ((1/2:ℝ):ℂ)^m =
      4 * Complex.I^k.val * ∫ y, F y ∂μ := by
    simpa only [F, J, w, μ, m, Complex.ofReal_div] using holo_subst k η hs hx
  have hden := pow_ne_zero m (Complex.ofReal_ne_zero.mpr hx.ne')
  calc
    (2*A) * (1/4:ℝ)^m / (m.factorial:ℝ) = 4 * (b*A) * (1/2:ℝ)^m := by
      rw [show (1/4:ℝ) = (1/2:ℝ)*(1/2:ℝ) by norm_num, mul_pow]
      dsimp only [b]
      ring
    _ ≤ 4 * ‖∫ y, F y ∂μ‖ * (1/2:ℝ)^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hint (by norm_num)) (pow_nonneg hx.le m)
    _ = ‖holo (fun t => (η (t/(1/2)):ℂ)) k.val‖ := by
      rw [(div_eq_iff hden).mp hscl]
      simp only [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one,
        Complex.norm_of_nonneg hx.le, show ‖(4:ℂ)‖ = 4 by norm_num]

#check holo_lower
#print axioms holo_lower
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
