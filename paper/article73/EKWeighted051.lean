import Height236

/-! # First absolute moment of the original positive W modes at any positive height -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open scoped UpperHalfPlane
open Filter Review200.PrintedRaw

namespace Audit236

/-- Symmetric convergence on every horizontal line suffices. The bound is on the
original W modes, so no division by a possibly vanishing Bessel value occurs. -/
theorem Sym150.weighted {x y : ℝ} {r : ℤ → ℂ} {g : ℍ → ℂ}
    (h : Sym150 x r g) (hx : 0 < x) (hy : 0 < y) :
    Summable (fun n : ℕ ↦ (n : ℝ) * ‖mode150 x r y n‖) := by
  obtain ⟨l, D, a, hl, hd, ha, hu, hw⟩ := W_drop hx hy
  have hb := (h l hl).eventually_bounded
  have hlt : ‖a‖ < 1 := by rwa [Real.norm_of_nonneg ha.le]
  have hs : Summable (fun n : ℕ ↦ D * ((n : ℝ) * a ^ n)) := by
    simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1 hlt).mul_left D
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [hw, hb, eventually_gt_atTop 0] with n hwn hbn hn
  have hn' : (n : ℤ) ≠ 0 := by omega
  have hm : ‖mode150 x r y n‖ ≤ D * a ^ n * ‖mode150 x r l n‖ := by
    simp only [mode150, ite_eq_right hn', Int.natAbs_natCast, norm_mul]
    rw [mul_left_comm (D * a ^ n)]
    exact mul_le_mul_of_nonneg_left hwn (norm_nonneg _)
  have hp : 0 ≤ (n : ℝ) * ‖mode150 x r y n‖ := by positivity
  rw [Real.norm_of_nonneg hp, mul_left_comm D]
  exact mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_of_le_one_right (by positivity) hbn.1)) (Nat.cast_nonneg n)

#print axioms Sym150.weighted

end Audit236
