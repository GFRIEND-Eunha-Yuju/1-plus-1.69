import Article169

/-! Symbolic bounds for the second tower level. -/
set_option autoImplicit false
namespace Article169.Tower52
open Real

private theorem log_lower (t : ℕ) : 2 * (10 : ℝ) ^ t ≤ log (E 2 t) := by
  have hten : 2 < log 10 := by
    rw [log_ten_eq]
    linarith only [log_two_gt_d9, log_five_gt_d9]
  rw [E_step 1 t, Nat.cast_pow, Nat.cast_ofNat, log_pow, E_one, Nat.cast_pow,
    Nat.cast_ofNat, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hten.le (by positivity)

theorem large : 2 * (10 : ℝ) ^ 10000 ≤ log (E 2 10000) :=
  log_lower 10000

theorem four : 4 ≤ (E 2 10000 : ℕ) :=
  le_trans (by decide : 4 ≤ 10000)
    ((P20.steps 10000 (by decide)).monotone (by decide : 0 ≤ 2))

private theorem second_strictMono : StrictMono (E 2) := by
  intro a b hab
  rw [E_step 1 a, E_step 1 b, E_one, E_one]
  exact Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) hab)

theorem below : E 2 10000 < threshold :=
  (second_strictMono (by decide : 10000 < 14000)).trans
    (P20.steps 14000 (by decide) (by decide : 2 < 7))

end Article169.Tower52
