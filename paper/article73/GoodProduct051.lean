import HydraSpectral051

/-! Pass from prime-power estimates to all positive indices coprime to the level. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachBelowTwo.Hydra051.Satake

/-- Neither multiplicativity nor a coefficient bound is needed at bad indices. -/
theorem good_product {q : ℕ} {a : ℕ → ℂ} {θ : ℝ} (h1 : a 1 = 1)
    (hmul : ∀ x y : ℕ, 0 < x → 0 < y → x.Coprime q → y.Coprime q → x.Coprime y →
      a (x * y) = a x * a y)
    (hpow : ∀ p : ℕ, p.Prime → p.Coprime q → ∀ k : ℕ,
      ‖a (p ^ k)‖ ≤ ((k : ℝ) + 1) * ((p : ℝ) ^ θ) ^ k) :
    ∀ n : ℕ, 0 < n → n.Coprime q → ‖a n‖ ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ θ := by
  intro n hn hnq
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (lt_irrefl 0 hn).elim
  | one => simp [h1]
  | prime_pow p k hp hk =>
    have hpq : p.Coprime q := hnq.coprime_dvd_left (dvd_pow_self p hk.ne')
    rw [Nat.divisors_prime_pow hp k, Finset.card_map, Finset.card_range,
      Nat.cast_add, Nat.cast_one, Nat.cast_pow, ← Real.rpow_pow_comm (Nat.cast_nonneg p)]
    exact hpow p hp hpq k
  | coprime x y hx hy hxy ihx ihy =>
    obtain ⟨hxq, hyq⟩ := Nat.coprime_mul_iff_left.mp hnq
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [hmul x y hx0 hy0 hxq hyq hxy, norm_mul, hxy.card_divisors_mul,
      Nat.cast_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg x) (Nat.cast_nonneg y)]
    rw [mul_mul_mul_comm]
    exact mul_le_mul (ihx hx0 hxq) (ihy hy0 hyq) (norm_nonneg _) (by positivity)

end GoldbachBelowTwo.Hydra051.Satake
