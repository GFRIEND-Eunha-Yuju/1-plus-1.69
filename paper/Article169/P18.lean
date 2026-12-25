import Article169.Basic

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace Article169.P18

theorem wedge_iff {r q : ℕ} (hr : 0 < r) (hq : 0 < q) :
    ((q : ℝ) ^ bAll < (r : ℝ)) ↔ (q : ℝ) < (r : ℝ) ^ (1 / bAll) := by
  have hb : 0 < bAll := by norm_num [bAll]
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [← Real.rpow_lt_rpow_iff hq'.le (Real.rpow_nonneg hr'.le (1 / bAll)) hb,
    ← Real.rpow_mul hr'.le, one_div, inv_mul_cancel₀ hb.ne', Real.rpow_one]

theorem sector {N r q : ℕ} (hr : 0 < r) (h : r < q) (hn : r * q < N) :
    (r : ℝ) < Real.sqrt (N : ℝ) := by
  apply Real.lt_sqrt_of_sq_lt
  rw [sq]
  exact_mod_cast (Nat.mul_lt_mul_of_pos_left h hr).trans hn

end Article169.P18
