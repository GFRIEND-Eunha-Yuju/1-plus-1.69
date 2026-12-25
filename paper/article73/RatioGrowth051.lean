import HydraSpectral051

/-! Transfer growth through a fixed nonzero coefficient, not necessarily the first one. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachBelowTwo.Hydra051.Satake

variable {q m : ℕ} {θ : ℝ} {a u : ℕ → ℂ}

/-- For each ε the same constant works for every positive index coprime to the level. -/
theorem ratio_growth_coprime (hm : 0 < m) (hu : u m ≠ 0)
    (hmul : ∀ n : ℕ, 0 < n → Nat.Coprime n q → u (n * m) = a n * u m)
    (growth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      ‖u n‖ ≤ C * (n : ℝ) ^ (θ + ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 0 < n → Nat.Coprime n q →
      ‖a n‖ ≤ C * (n : ℝ) ^ (θ + ε) := by
  intro ε hε
  obtain ⟨C, hC⟩ := growth ε hε
  refine ⟨C * (m : ℝ) ^ (θ + ε) / ‖u m‖, ?_⟩
  intro n hn hnq
  have h := hC (n * m) (Nat.mul_pos hn hm)
  rw [hmul n hn hnq, norm_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg n) (Nat.cast_nonneg m)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr hu), mul_right_comm C, mul_assoc C]
  exact h

/-- Growth along all powers of a prime away from the level, including exponent zero. -/
theorem ratio_growth (hm : 0 < m) (hu : u m ≠ 0)
    (hmul : ∀ n : ℕ, 0 < n → Nat.Coprime n q → u (n * m) = a n * u m)
    (growth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      ‖u n‖ ≤ C * (n : ℝ) ^ (θ + ε))
    {p : ℕ} (hp : Nat.Prime p) (hpq : Nat.Coprime p q) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ k : ℕ,
      ‖a (p ^ k)‖ ≤ C * ((p ^ k : ℕ) : ℝ) ^ (θ + ε) := by
  intro ε hε
  obtain ⟨C, hC⟩ := ratio_growth_coprime hm hu hmul growth ε hε
  exact ⟨C, fun k ↦ hC (p ^ k) (pow_pos hp.pos k) (hpq.pow_left k)⟩

end GoldbachBelowTwo.Hydra051.Satake
