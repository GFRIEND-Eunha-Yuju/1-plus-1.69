import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! R57. Cauchy on the fixed vertical interval, followed by the substitution
`y = v / t`. Keeping the reciprocal weight costs only `log 2` per strip. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open MeasureTheory Set

namespace GoldbachBelowTwo.Hydra051.Vertical57

/-- Weighted Cauchy on the interval of length one. Complete the square with
weight `v` before integrating; no division by the energy is needed. -/
theorem cauchy_log {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (1 : ℝ) 2)) :
    ‖∫ v in (1 : ℝ)..2, g v‖ ^ 2 ≤
      Real.log 2 * ∫ v in (1 : ℝ)..2, v * ‖g v‖ ^ 2 := by
  let L := Real.log 2
  let s := ‖∫ v in (1 : ℝ)..2, g v‖
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hs : 0 ≤ s := norm_nonneg _
  have hi : IntervalIntegrable (fun v : ℝ => v⁻¹) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable_of_Icc h12
    exact continuousOn_id.inv₀ fun v hv => (zero_lt_one.trans_le hv.1).ne'
  have he : IntervalIntegrable (fun v : ℝ => v * ‖g v‖ ^ 2) volume 1 2 :=
    (continuousOn_id.mul (hg.norm.pow 2)).intervalIntegrable_of_Icc h12
  have hn := hg.norm.intervalIntegrable_of_Icc (μ := volume) h12
  have hlog : (∫ v in (1 : ℝ)..2, v⁻¹) = L := by
    simpa only [div_one] using integral_inv_of_pos (a := (1 : ℝ)) (b := 2) zero_lt_one (by norm_num)
  have hmain : 2 * L * s * s ≤
      L ^ 2 * (∫ v in (1 : ℝ)..2, v * ‖g v‖ ^ 2) + s ^ 2 * L := by
    calc
      _ ≤ 2 * L * s * (∫ v in (1 : ℝ)..2, ‖g v‖) :=
        mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm h12)
          (by positivity)
      _ = ∫ v in (1 : ℝ)..2, 2 * L * s * ‖g v‖ :=
        (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ v in (1 : ℝ)..2, L ^ 2 * (v * ‖g v‖ ^ 2) + s ^ 2 * v⁻¹ := by
        refine intervalIntegral.integral_mono_on h12 (hn.const_mul _)
          ((he.const_mul _).add (hi.const_mul _)) ?_
        intro v hv
        have hv0 := zero_lt_one.trans_le hv.1
        change 2 * L * s * ‖g v‖ ≤ L ^ 2 * (v * ‖g v‖ ^ 2) + s ^ 2 * v⁻¹
        field_simp
        nlinarith only [sq_nonneg (L * v * ‖g v‖ - s)]
      _ = _ := by
        rw [intervalIntegral.integral_add (he.const_mul _) (hi.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hlog]
  change s ^ 2 ≤ L * _
  apply le_of_mul_le_mul_left _ hL
  nlinarith only [hmain]

/-- Exact transformed strip energy, including the Jacobian. No continuity
is required for this identity of interval integrals. -/
theorem strip_energy {t : ℝ} (h : 0 < t) (f : ℝ → ℂ) :
    (∫ v in (1 : ℝ)..2, v * ‖(f (v/t) / (Real.sqrt (v/t) : ℂ)) / (v : ℂ)‖ ^ 2) =
      ∫ y in (1 : ℝ)/t..2/t, ‖f y‖ ^ 2 / y ^ 2 := by
  let F := fun y : ℝ => ‖f y‖ ^ 2 / y ^ 2
  calc
    _ = ∫ v in (1 : ℝ)..2, t⁻¹ * F (v / t) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hv
      have hv0 : 0 < v := zero_lt_one.trans_le hv.1
      have hy := div_pos hv0 h
      dsimp only [F]
      rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hv0.le,
        div_pow, div_pow, Real.sq_sqrt hy.le]
      field_simp
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      exact intervalIntegral.inv_smul_integral_comp_div F t

/-- Single-strip bound retaining the Cauchy factor `∫₁² dv/v`. -/
theorem vertical_log {t : ℝ} (h : 0 < t) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc (1/t) (2/t))) :
    ‖∫ v in (1 : ℝ)..2, (f (v/t) / (Real.sqrt (v/t) : ℂ)) / (v : ℂ)‖ ^ 2 ≤
      Real.log 2 * ∫ y in (1 : ℝ)/t..2/t, ‖f y‖ ^ 2 / y ^ 2 := by
  rw [← strip_energy h f]
  apply cauchy_log
  have hc : ContinuousOn (fun v : ℝ => v / t) (Icc 1 2) :=
    (continuous_id.div_const t).continuousOn
  have hm : MapsTo (fun v : ℝ => v / t) (Icc 1 2) (Icc (1/t) (2/t)) :=
    fun _ hv => ⟨div_le_div_of_nonneg_right hv.1 h.le, div_le_div_of_nonneg_right hv.2 h.le⟩
  refine ((hf.comp hc hm).div (Complex.continuous_ofReal.comp_continuousOn hc.sqrt) ?_).div
    Complex.continuous_ofReal.continuousOn ?_
  · intro v hv
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (div_pos (zero_lt_one.trans_le hv.1) h)).ne'
  · intro v hv
    exact Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hv.1).ne'

/-- Unit-cost version for an individual strip. -/
theorem vertical_one {t : ℝ} (h : 0 < t) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc (1/t) (2/t))) :
    ‖∫ v in (1 : ℝ)..2, (f (v/t) / (Real.sqrt (v/t) : ℂ)) / (v : ℂ)‖ ^ 2 ≤
      ∫ y in (1 : ℝ)/t..2/t, ‖f y‖ ^ 2 / y ^ 2 := by
  refine (vertical_log h f hf).trans (mul_le_of_le_one_left ?_ ?_)
  · exact intervalIntegral.integral_nonneg (div_le_div_of_nonneg_right (by norm_num) h.le)
      (fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)

/-- Requested bound, with no hypothesis outside `[1/t,2/t]`. -/
theorem vertical {t : ℝ} (h : 0 < t) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc (1/t) (2/t))) :
    ‖∫ v in (1 : ℝ)..2, (f (v/t) / (Real.sqrt (v/t) : ℂ)) / (v : ℂ)‖ ^ 2 ≤
      2 * ∫ y in (1 : ℝ)/t..2/t, ‖f y‖ ^ 2 / y ^ 2 := by
  have H := vertical_one h f hf
  exact H.trans (le_mul_of_one_le_left ((sq_nonneg _).trans H) (by norm_num))

#print axioms cauchy_log
#print axioms strip_energy
#print axioms vertical_log
#print axioms vertical_one
#print axioms vertical

end GoldbachBelowTwo.Hydra051.Vertical57
