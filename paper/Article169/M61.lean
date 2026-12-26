import Article169.M50

/-! Integrating a uniform error against the derivative of a positive integer power. -/
noncomputable section
set_option autoImplicit false
namespace Article169.M61
open Article169.M50 Finset Real Y05 Y15

variable {T : ℝ} {j : ℕ} {f : ℝ → ℝ}

/-- The kernel has total mass T^j, including the constant kernel at j = 1. -/
theorem kernel_mass (T : ℝ) (hj : 1 ≤ j) :
    (∫ u in (0 : ℝ)..T, (j : ℝ) * u ^ (j - 1)) = T ^ j := by
  have hj0 : j ≠ 0 := by omega
  have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
  have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
    rw [Nat.cast_sub hj, Nat.cast_one, sub_add_cancel]
  rw [intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel hj,
    zero_pow hj0, sub_zero, hcast]
  field_simp

/-- Exact first moment of the kernel. -/
theorem kernel_moment (T : ℝ) (hj : 1 ≤ j) :
    (∫ u in (0 : ℝ)..T, (j : ℝ) * u ^ (j - 1) * u) =
      (j : ℝ) / (j + 1) * T ^ (j + 1) := by
  calc
    _ = ∫ u in (0 : ℝ)..T, (j : ℝ) * u ^ j := by
      apply intervalIntegral.integral_congr
      intro u _
      dsimp only
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hj]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero j),
        sub_zero]
      ring

/-- A uniform deviation from the identity costs at most the deviation times the mass. -/
theorem weighted_integral_error {E : ℝ} (hT : 0 ≤ T) (hj : 1 ≤ j)
    (h : ∀ x ∈ Set.Icc 0 T, x - E ≤ f x ∧ f x ≤ x + E)
    (hint : IntervalIntegrable (fun u => (j : ℝ) * u ^ (j - 1) * f u)
      MeasureTheory.volume 0 T) :
    |(∫ u in (0 : ℝ)..T, (j : ℝ) * u ^ (j - 1) * f u) -
      (j : ℝ) / (j + 1) * T ^ (j + 1)| ≤ E * T ^ j := by
  have hlin : IntervalIntegrable (fun u : ℝ => (j : ℝ) * u ^ (j - 1) * u)
      MeasureTheory.volume 0 T := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmaj : IntervalIntegrable (fun u : ℝ => E * ((j : ℝ) * u ^ (j - 1)))
      MeasureTheory.volume 0 T := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [← kernel_moment T hj, ← intervalIntegral.integral_sub hint hlin,
    ← kernel_mass T hj, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hT).trans
    (intervalIntegral.integral_mono_on hT (hint.sub hlin).abs hmaj ?_)
  intro u hu
  have hpos : 0 ≤ (j : ℝ) * u ^ (j - 1) :=
    mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hu.1 _)
  have he : |f u - u| ≤ E := by
    obtain ⟨hl, hr⟩ := h u hu
    rw [abs_le]
    constructor <;> linarith only [hl, hr]
  rw [← mul_sub, abs_mul, abs_of_nonneg hpos, mul_comm E]
  exact mul_le_mul_of_nonneg_left he hpos

/-- The ten-unit error bound for the weighted integral. -/
theorem weighted_integral_bound (hT : 0 < T) (hj : 1 ≤ j)
    (h : ∀ x ∈ Set.Icc 0 T, x - 10 ≤ f x ∧ f x ≤ x + 10)
    (hint : IntervalIntegrable (fun u => (j : ℝ) * u ^ (j - 1) * f u)
      MeasureTheory.volume 0 T) :
    |(∫ u in (0 : ℝ)..T, (j : ℝ) * u ^ (j - 1) * f u) -
      (j : ℝ) / (j + 1) * T ^ (j + 1)| ≤ 10 * T ^ j :=
  weighted_integral_error hT.le hj h hint

end Article169.M61
