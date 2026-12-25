import Article169.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.P17

theorem ipow {r q a b : ℕ} (hb : 0 < b) :
    ((r : ℝ) ≤ (q : ℝ) ^ ((a : ℝ) / b)) ↔ r ^ b ≤ q ^ a := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg r) (Real.rpow_nonneg hq _) hb.ne',
    ← Real.rpow_mul_natCast hq, div_mul_cancel₀ _ hb', Real.rpow_natCast,
    ← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_le]

theorem pin170 {r q : ℕ} :
    ((r : ℝ) ≤ (q : ℝ) ^ b170) ↔ r ^ 500000 ≤ q ^ 349999 := by
  simpa only [b170, Nat.cast_ofNat] using
    (ipow (r := r) (q := q) (a := 349999) (b := 500000) (by decide))

theorem pinAll {r q : ℕ} :
    ((r : ℝ) ≤ (q : ℝ) ^ bAll) ↔ r ^ 2500 ≤ q ^ 2499 := by
  simpa only [bAll, Nat.cast_ofNat] using
    (ipow (r := r) (q := q) (a := 2499) (b := 2500) (by decide))

end Article169.P17
