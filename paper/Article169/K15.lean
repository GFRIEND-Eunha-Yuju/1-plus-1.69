import Article169.Credit

/-! A logarithmic lower bound at the tower threshold. -/
set_option autoImplicit false
namespace Article169.K15

/-- Compare the outer exponent with the first tower level before taking logs. -/
theorem huge {N : ℕ} (hn : threshold ≤ N) : (10 : ℝ) ^ 240 ≤ Real.log N := by
  have lower (t : ℕ) (ht : 240 ≤ t) : 10 ^ 240 ≤ E 6 t := by
    have h : E 1 t ≤ E 6 t := (P20.steps t (by omega)).monotone (by decide : 1 ≤ 6)
    rw [E_one] at h
    exact (Nat.pow_le_pow_right (by decide) ht).trans h
  have hk := lower 14000 (by decide)
  unfold threshold at hn
  rw [E_step 6] at hn
  generalize E 6 14000 = k at hk hn
  have hl := Real.log_le_log (show (0 : ℝ) < ((10 ^ k : ℕ) : ℝ) by positivity)
    (show ((10 ^ k : ℕ) : ℝ) ≤ N by exact_mod_cast hn)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hl
  have ht : 1 ≤ Real.log 10 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr (Real.exp_one_lt_three.le.trans (by norm_num))
  exact le_trans (show (10 : ℝ) ^ 240 ≤ k by exact_mod_cast hk)
    ((le_mul_of_one_le_right (Nat.cast_nonneg k) ht).trans hl)

end Article169.K15
