import Article169.M50

/-! A fourth-moment estimate for the Selberg polynomial. -/
noncomputable section
set_option autoImplicit false

namespace Article169.M54
open Article169.M50 Finset Real Y05 Y15

/-- Keep the zeroth power explicit to include the total mass in the same sum. -/
theorem Q_expand (x : ℝ) :
    Q x = 0.090601 * x^0 - 0.3311 * x^1 + 0.3928 * x^2 - 0.165 * x^3 + 0.0225 * x^4 := by
  unfold Q
  ring

/-- The weighted polynomial sum is an exact linear combination of the moments. -/
theorem sum_Q_eq (N : ℕ) (s : Finset ℕ) :
    (∑ u ∈ s.powerset, g (a N) u * Q (y N s u)) =
      0.090601 * M N s 0 - 0.3311 * M N s 1 + 0.3928 * M N s 2 -
      0.165 * M N s 3 + 0.0225 * M N s 4 := by
  have weighted (w x : ℝ) :
      w * Q x = 0.090601 * (w * x^0) - 0.3311 * (w * x^1) + 0.3928 * (w * x^2) -
        0.165 * (w * x^3) + 0.0225 * (w * x^4) := by
    rw [Q_expand]
    ring
  simp only [weighted, sum_add_distrib, sum_sub_distrib, ← mul_sum, M]

/-- The negative cubic coefficient uses the lower bound on the third moment. -/
theorem sum_Q_le {N : ℕ} {s : Finset ℕ}
    (hv : V N s ≤ 1.001) (hc : 0.66 ≤ C N s) (hk : K N s ≤ 0.51)
    (ha : 0 ≤ M50.A N s) (hv0 : 0 ≤ V N s)
    (h0 : M N s 0 = M50.A N s) (h1 : M N s 1 = 0)
    (h2 : M N s 2 = M50.A N s * V N s) (h3 : M N s 3 = M50.A N s * C N s)
    (h4 : M N s 4 ≤ M50.A N s * (3 * (V N s)^2 + K N s)) :
    (∑ u ∈ s.powerset, g (a N) u * Q (y N s u)) ≤ 0.46 * M50.A N s := by
  rw [sum_Q_eq, h0, h1, h2, h3]
  have hv2 := pow_le_pow_left₀ hv0 hv 2
  linarith only [ha, h4, mul_le_mul_of_nonneg_left hv ha,
    mul_le_mul_of_nonneg_left hc ha, mul_le_mul_of_nonneg_left hk ha,
    mul_le_mul_of_nonneg_left hv2 ha]

end Article169.M54
