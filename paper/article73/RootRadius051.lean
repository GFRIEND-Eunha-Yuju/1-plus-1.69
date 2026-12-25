import Mathlib

/-! A radius bound for either root of a quadratic Hecke recurrence.
No separation of the roots or uniformity of the growth constants is needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachBelowTwo.Hydra051.Satake

variable {α β c : ℂ} {u : ℕ → ℂ} {R : ℝ}

/-- Eliminate the other root without dividing by the difference of the roots. -/
theorem root_pow_succ (hsum : α + β = c) (hprod : α * β = 1)
    (h0 : u 0 = 1) (h1 : u 1 = c)
    (hrec : ∀ k, u (k + 2) = c * u (k + 1) - u k) (k : ℕ) :
    α ^ (k + 1) = u (k + 1) - β * u k := by
  induction k with
  | zero =>
    change α ^ 1 = u 1 - β * u 0
    rw [pow_one, h1, h0, mul_one, ← hsum, add_sub_cancel_right]
  | succ k ih =>
    rw [pow_succ' α (k + 1), ih, mul_sub, ← mul_assoc α β, hprod, one_mul,
      hrec k, ← hsum]
    ring

/-- Growth at every strictly larger radius bounds the root at the endpoint. -/
theorem root_radius (hsum : α + β = c) (hprod : α * β = 1)
    (h0 : u 0 = 1) (h1 : u 1 = c)
    (hrec : ∀ k, u (k + 2) = c * u (k + 1) - u k)
    (hR : 0 < R) (growth : ∀ S : ℝ, R < S → ∃ C : ℝ, ∀ k : ℕ, ‖u k‖ ≤ C * S ^ k) :
    ‖α‖ ≤ R := by
  apply le_of_not_gt
  intro h
  obtain ⟨S, hRS, hSα⟩ := exists_between h
  have hS : 0 < S := hR.trans hRS
  have hα : 0 < ‖α‖ := hS.trans hSα
  obtain ⟨C, hC⟩ := growth S hRS
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C * (S + ‖β‖) / ‖α‖) ((one_lt_div hS).2 hSα)
  rw [div_pow, div_lt_div_iff₀ hα (pow_pos hS k), ← pow_succ] at hk
  apply hk.not_ge
  calc
    ‖α‖ ^ (k + 1) = ‖u (k + 1) - β * u k‖ := by
      rw [← norm_pow, root_pow_succ hsum hprod h0 h1 hrec k]
    _ ≤ ‖u (k + 1)‖ + ‖β * u k‖ := norm_sub_le _ _
    _ ≤ C * S ^ (k + 1) + ‖β‖ * (C * S ^ k) := by
      rw [norm_mul]
      exact add_le_add (hC (k + 1)) (mul_le_mul_of_nonneg_left (hC k) (norm_nonneg β))
    _ = C * (S + ‖β‖) * S ^ k := by rw [pow_succ]; ring

end GoldbachBelowTwo.Hydra051.Satake
