import Mathlib

/-! The local quadratic recurrence with unit root product, including repeated roots. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachBelowTwo.Hydra051.Satake

variable {α β c : ℂ} {u : ℕ → ℂ} {R : ℝ}

/-- Reduce the second-order recurrence to a first-order one without dividing by `α - β`. -/
theorem succ_eq (hsum : α + β = c) (hprod : α * β = 1)
    (h0 : u 0 = 1) (h1 : u 1 = c)
    (hrec : ∀ k, u (k + 2) = c * u (k + 1) - u k) (k : ℕ) :
    u (k + 1) = α ^ (k + 1) + β * u k := by
  induction k with
  | zero =>
    change u 1 = α ^ 1 + β * u 0
    rw [h1, pow_one, h0, mul_one, hsum]
  | succ k ih =>
    calc
      u (k + 2) = (α + β) * u (k + 1) - u k := by rw [hrec k, hsum]
      _ = α * (u (k + 1) - β * u k) + β * u (k + 1) := by
        rw [mul_sub, ← mul_assoc α β, hprod, one_mul, add_mul, add_sub_right_comm]
      _ = α ^ (k + 2) + β * u (k + 1) := by
        rw [sub_eq_iff_eq_add.mpr ih, pow_succ' α (k + 1)]

/-- A common upper bound for the root norms gives the prime-power coefficient bound. -/
theorem norm_le (hsum : α + β = c) (hprod : α * β = 1)
    (h0 : u 0 = 1) (h1 : u 1 = c)
    (hrec : ∀ k, u (k + 2) = c * u (k + 1) - u k)
    (hα : ‖α‖ ≤ R) (hβ : ‖β‖ ≤ R) :
    ∀ k : ℕ, ‖u k‖ ≤ ((k : ℝ) + 1) * R ^ k := by
  have hR : 0 ≤ R := (norm_nonneg β).trans hβ
  intro k
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    calc
      ‖u (k + 1)‖ = ‖α ^ (k + 1) + β * u k‖ := by rw [succ_eq hsum hprod h0 h1 hrec k]
      _ ≤ ‖α ^ (k + 1)‖ + ‖β * u k‖ := norm_add_le _ _
      _ ≤ R ^ (k + 1) + R * (((k : ℝ) + 1) * R ^ k) := by
        rw [norm_pow, norm_mul]
        exact add_le_add (pow_le_pow_left₀ (norm_nonneg α) hα _)
          (mul_le_mul hβ ih (norm_nonneg _) hR)
      _ = ((k.succ : ℝ) + 1) * R ^ (k + 1) := by
        rw [Nat.cast_succ, pow_succ]
        ring

end GoldbachBelowTwo.Hydra051.Satake
