import EKCut051
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # A cubic majorant for the EK cut

On the real axis retain the first three terms of `sinh`; on the complementary
segment use Jordan's inequality. The value of `wt` at the origin is separate.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace GoldbachBelowTwo.Hydra051.EKUnique

private theorem sinh_lower {x : ℝ} (hx : 0 ≤ x) :
    x + x ^ 3 / 6 + x ^ 5 / 120 ≤ Real.sinh x := by
  have h := sum_le_hasSum (Finset.range 3) (fun n _ ↦ by positivity) (Real.hasSum_sinh x)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

private theorem real_ratio {u : ℝ} (hu : 0 < u) :
    Real.pi * u / Real.sinh (Real.pi * u) ≤ 3 * ((1 + u) ^ 3)⁻¹ := by
  let x := Real.pi * u
  have hx : 0 < x := mul_pos Real.pi_pos hu
  have h3 : 3 * u ≤ x := mul_le_mul_of_nonneg_right Real.pi_gt_three.le hu.le
  have hp : (1 + u) ^ 3 ≤ 3 * (1 + x ^ 2 / 6 + x ^ 4 / 120) := by
    calc
      (1 + u) ^ 3 ≤ 3 * (1 + (3 * u) ^ 2 / 6 + (3 * u) ^ 4 / 120) := by
        linarith only [sq_nonneg (3 * u - 4), sq_nonneg (u ^ 2 - u / 2), sq_nonneg u,
          show 0 ≤ u ^ 4 by positivity]
      _ ≤ _ := by gcongr
  rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.sinh_pos_iff.mpr hx) (by positivity)]
  calc
    x * (1 + u) ^ 3 ≤ x * (3 * (1 + x ^ 2 / 6 + x ^ 4 / 120)) :=
      mul_le_mul_of_nonneg_left hp hx.le
    _ = 3 * (x + x ^ 3 / 6 + x ^ 5 / 120) := by ring
    _ ≤ 3 * Real.sinh x := mul_le_mul_of_nonneg_left (sinh_lower hx.le) (by norm_num)

private theorem imag_ratio {y : ℝ} (hy : y ≠ 0) (hs : 2 * |y| ≤ 1) :
    |Real.pi * y| / |Real.sin (Real.pi * y)| ≤ 3 := by
  have hπ := Real.pi_pos
  have hhalf : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hπ]
    linarith only [mul_le_mul_of_nonneg_left hs hπ.le]
  have hj := Real.mul_abs_le_abs_sin hhalf
  have hd : 0 < |Real.sin (Real.pi * y)| :=
    lt_of_lt_of_le (mul_pos (by positivity) (abs_pos.mpr (mul_ne_zero hπ.ne' hy))) hj
  calc
    _ ≤ Real.pi / 2 := by
      apply (div_le_iff₀ hd).mpr
      calc
        |Real.pi * y| = Real.pi / 2 * (2 / Real.pi * |Real.pi * y|) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hj Real.pi_div_two_pos.le
    _ ≤ 3 := by linarith only [Real.pi_lt_four]

/-- Uniform on the closed spectral cross, including zero and both imaginary endpoints. -/
theorem wt_cubic {t : ℂ} (ht : onCross t) : ‖wt t‖ ≤ 3 * ((1 + |t.re|) ^ 3)⁻¹ := by
  by_cases hz : t = 0
  · norm_num [hz, wt]
  rw [wt, ite_eq_right hz]
  have hm := ht.2
  rw [sq, Complex.mul_im] at hm
  have hp : t.im * t.re = 0 := by linarith only [hm]
  rcases mul_eq_zero.mp hp with hi | hr
  · have he : (t.re : ℂ) = t := by apply Complex.ext <;> simp [hi]
    have hn : t.re ≠ 0 := fun h ↦ hz (by rw [← he, h, Complex.ofReal_zero])
    rw [← he, Complex.ofReal_re, ← Complex.ofReal_mul, ← Complex.ofReal_sinh, norm_div,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos]
    exact real_ratio (abs_pos.mpr hn)
  · have he : (t.im : ℂ) * Complex.I = t := by apply Complex.ext <;> simp [hr]
    have hn : t.im ≠ 0 := fun h ↦ hz (by rw [← he, h, Complex.ofReal_zero, zero_mul])
    rw [hr, ← he, ← mul_assoc, ← Complex.ofReal_mul, Complex.sinh_mul_I, ← Complex.ofReal_sin,
      mul_div_mul_right _ _ Complex.I_ne_zero, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    simpa only [abs_zero, add_zero, one_pow, inv_one, mul_one] using imag_ratio hn ht.1

/-- The extra inverse cubic term in `major` costs exactly one in the bound. -/
theorem major_le_four {t : ℂ} (ht : onCross t) : major t ≤ 4 * ((1 + |t.re|) ^ 3)⁻¹ := by
  unfold major
  linarith only [wt_cubic ht]

theorem major_bound : ∃ C : ℝ, 0 < C ∧ ∀ t : ℂ, strip t →
    major t ≤ C * ((1 + |t.re|) ^ 3)⁻¹ := by
  exact ⟨4, by norm_num, fun t ht ↦ major_le_four (t := t) ⟨ht.1.le, ht.2⟩⟩

end GoldbachBelowTwo.Hydra051.EKUnique
