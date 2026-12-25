import Article169.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.P09

theorem tail {L : ℝ} (hL : 980 ≤ L) :
    L^2 / 0.65 * (Real.exp (-0.755 * L) + Real.exp (-(1-0.245*(1+1/bAll))*L)) ≤ 1/10^16 := by
  have h0 : 0 ≤ L := by linarith
  have hc : (0.5 : ℝ) ≤ 1 - 0.245 * (1 + 1 / bAll) := by norm_num [bAll]
  have h₁ : Real.exp (-0.755 * L) ≤ Real.exp (-(L / 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h₂ : Real.exp (-(1 - 0.245 * (1 + 1 / bAll)) * L) ≤ Real.exp (-(L / 2)) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hc h0])
  have hx : L / 64 ≤ Real.exp (L / 64) := by linarith [Real.add_one_le_exp (L / 64)]
  have ht : 10 ≤ Real.exp (L / 64) := by linarith
  have hpow : (L / 64)^2 * 10^30 ≤ Real.exp (L / 2) := by
    calc
      _ ≤ Real.exp (L / 64)^2 * Real.exp (L / 64)^30 := by gcongr
      _ = Real.exp (L / 64)^32 := (pow_add _ 2 30).symm
      _ = Real.exp (L / 2) := by rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  calc
    _ ≤ L^2 / 0.65 * (Real.exp (-(L / 2)) + Real.exp (-(L / 2))) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = (L^2 / 0.65 * 2) / Real.exp (L / 2) := by rw [Real.exp_neg]; ring
    _ ≤ 1 / 10^16 := by
      apply (div_le_iff₀ (Real.exp_pos _)).2
      calc
        _ = (2 / 0.65) * L^2 := by ring
        _ ≤ (1 / 10^16 * (1 / 64)^2 * 10^30) * L^2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg L)
        _ = 1 / 10^16 * ((L / 64)^2 * 10^30) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

end Article169.P09
