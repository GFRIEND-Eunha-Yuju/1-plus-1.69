import R75.Near
import R75.Middle
import R75.Far
set_option autoImplicit false
open MeasureTheory Set
namespace R75
/-- Local Fourier envelope, with a finite cut. Only intervals away from 0 use reciprocal bounds. -/
def Envelope (Y R : ℝ) (F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Icc 0 R) ∧ (∀ w ∈ Icc 0 R, F w ≤ 3 / Y) ∧
  (∀ w ∈ Icc Y 1, F w ≤ 3 / w) ∧ (∀ w ∈ Icc 1 R, F w ≤ (5 / max 1 Y) / w ^ 2)

theorem cap {Y R : ℝ} {F : ℝ → ℝ} (hy : 0 < Y) (hr : 1 ≤ R) (h : Envelope Y R F) :
    8 * (∫ w in (0:ℝ)..R, F w) ≤ 128 * ((1 + |Real.log Y|) / (1 + Y)) := by
  obtain ⟨hf,h0,hm,hf'⟩ := h
  have f0 := hf.mono (Icc_subset_Icc (le_refl 0) hr)
  have f1 := hf.mono (Icc_subset_Icc zero_le_one (le_refl R))
  have ff := far_integral hr (by positivity : (0:ℝ) ≤ 5 / max 1 Y) f1 hf'
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ContinuousOn.intervalIntegrable_of_Icc zero_le_one f0)
    (ContinuousOn.intervalIntegrable_of_Icc hr f1)]
  have hl := abs_nonneg (Real.log Y)
  rcases le_total 1 Y with hy1 | hy1
  · rw [max_eq_right hy1] at ff
    have n := near_integral zero_le_one f0 (fun w hw => h0 w ⟨hw.1, hw.2.trans hr⟩)
    calc
      _ ≤ 8 * (1 * (3 / Y) + 5 / Y) := by linarith
      _ ≤ _ := by field_simp; nlinarith [mul_nonneg hy.le hl]
  · rw [max_eq_left hy1, div_one] at ff
    have fY := f0.mono (Icc_subset_Icc (le_refl 0) hy1)
    have fM := f0.mono (Icc_subset_Icc hy.le (le_refl 1))
    have n := near_integral hy.le fY (fun w hw => h0 w ⟨hw.1, (hw.2.trans hy1).trans hr⟩)
    rw [mul_div_cancel₀ _ hy.ne'] at n
    have l := log_integral hy hy1 fM hm
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ContinuousOn.intervalIntegrable_of_Icc hy.le fY)
      (ContinuousOn.intervalIntegrable_of_Icc hy1 fM)]
    calc
      _ ≤ 8 * (3 + 3 * |Real.log Y| + 5) := by linarith
      _ ≤ _ := by field_simp; nlinarith [mul_nonneg (sub_nonneg.mpr hy1) hl]
end R75
