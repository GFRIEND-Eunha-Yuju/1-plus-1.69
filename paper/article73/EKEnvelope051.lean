import EKPolynomial051

/-! # A uniform quartic bound for the Euler expansion of the cutoff -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace GoldbachBelowTwo.Hydra051.EKLimit

private theorem envelope_add {u v A B W : ℝ} (hu : |u| ≤ A * W) (hv : |v| ≤ B * W) :
    |u + v| ≤ (A + B) * W := by
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add hu hv)

/-- A coefficient of degree at most four, multiplied by a bounded scalar.
The witness is the coefficient ℓ¹ norm times the scalar bound. -/
private theorem quartic_envelope {C : ℝ} (hC : 0 ≤ C) (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {x u : ℝ}, 0 < x → |u| ≤ C →
      |(a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4) * u| ≤ D * (1 + x ^ 4) := by
  refine ⟨(|a₀| + |a₁| + |a₂| + |a₃| + |a₄|) * C, by positivity, ?_⟩
  intro x u hx hu
  have hm (a : ℝ) (j : ℕ) (hj : j ≤ 4) : |a * x ^ j| ≤ |a| * (1 + x ^ 4) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx.le j)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases le_total x 1 with h | h
    · exact (pow_le_one₀ hx.le h).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h hj).trans (le_add_of_nonneg_left zero_le_one)
  have h₀ : |a₀| ≤ |a₀| * (1 + x ^ 4) := by
    simpa only [pow_zero, mul_one] using hm a₀ 0 (by decide)
  have h₁ : |a₁ * x| ≤ |a₁| * (1 + x ^ 4) := by
    simpa only [pow_one] using hm a₁ 1 (by decide)
  have h₂ := envelope_add (envelope_add h₀ h₁) (hm a₂ 2 (by decide))
  have hp := envelope_add (envelope_add h₂ (hm a₃ 3 (by decide))) (hm a₄ 4 (by decide))
  rw [abs_mul, mul_right_comm _ C]
  exact mul_le_mul hp hu (abs_nonneg _) ((abs_nonneg _).trans hp)

/-- The constant depends only on `b` and `C`, not on the cutoff or the point.
Only the five pointwise bounds on the Euler iterates are needed. -/
theorem expansion_envelope (b C : ℝ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (χ : ℝ → ℝ) (x : ℝ), 0 < x →
      (∀ j : ℕ, j ≤ 4 → |((polyE (F := ℝ))^[j] χ) x| ≤ C) →
      |polyExpansion b χ x| ≤ D * (1 + x ^ 4) := by
  let r := Real.cosh b
  let k := 1 - r ^ 2
  -- With z = r*x and w = k*x², list the coefficients in ascending powers of x.
  obtain ⟨D₀, hD₀, e₀⟩ := quartic_envelope hC 1 (-15 * r) (15 * r ^ 2 - 10 * k)
    (10 * r * k) (k ^ 2)
  obtain ⟨D₁, hD₁, e₁⟩ := quartic_envelope hC 4 (-28 * r) (16 * r ^ 2 - 8 * k) (4 * r * k) 0
  obtain ⟨D₂, hD₂, e₂⟩ := quartic_envelope hC 6 (-18 * r) (4 * r ^ 2 - 2 * k) 0 0
  obtain ⟨D₃, hD₃, e₃⟩ := quartic_envelope hC 4 (-4 * r) 0 0 0
  refine ⟨D₀ + D₁ + D₂ + D₃ + C, by positivity, ?_⟩
  intro χ x hx hχ
  have h₀ : |χ x| ≤ C := hχ 0 (by decide)
  have h₁ : |polyE χ x| ≤ C := hχ 1 (by decide)
  have h₂ : |polyE (polyE χ) x| ≤ C := hχ 2 (by decide)
  have h₃ : |polyE (polyE (polyE χ)) x| ≤ C := hχ 3 (by decide)
  have h₄ : |polyE (polyE (polyE (polyE χ))) x| ≤ C * (1 + x ^ 4) :=
    (hχ 4 (by decide)).trans (le_mul_of_one_le_right hC (le_add_of_nonneg_right (by positivity)))
  have h01 := envelope_add (e₀ hx h₀) (e₁ hx h₁)
  have h0123 := envelope_add (envelope_add h01 (e₂ hx h₂)) (e₃ hx h₃)
  refine le_trans (le_of_eq ?_) (envelope_add h0123 h₄)
  apply congrArg (fun a : ℝ ↦ |a|)
  dsimp only [polyExpansion, k, r]
  ring

end GoldbachBelowTwo.Hydra051.EKLimit
