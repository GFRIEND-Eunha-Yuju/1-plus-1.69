import Article169.M50

/-! Scalar identities for inserting one prime into the centered moment sums. -/
noncomputable section
set_option autoImplicit false

namespace Article169.M52
open Article169.M50 Finset Real Y05 Y15

variable {N p : ℕ}

/-- Factor out the total weight of the two branches. -/
private theorem normalize {b : ℝ} (hb : b < 1) (u w : ℝ) :
    u + b / (1 - b) * w = (1 - b)⁻¹ * ((1 - b) * u + b * w) := by
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hb).ne', one_mul]
  ring

/-- Centering cancels the linear shift. -/
theorem raw_one (ha : 0 < a N p ∧ a N p < 1) (x : ℝ) :
    (x - t N p * a N p) ^ 1 + a N p / (1 - a N p) * (x + t N p * (1 - a N p)) ^ 1 =
      (1 - a N p)⁻¹ * x ^ 1 := by
  rw [normalize ha.2]
  congr 1
  ring

/-- The second moment gains the local variance. -/
theorem raw_two (ha : 0 < a N p ∧ a N p < 1) (x : ℝ) :
    (x - t N p * a N p) ^ 2 + a N p / (1 - a N p) * (x + t N p * (1 - a N p)) ^ 2 =
      (1 - a N p)⁻¹ * (x ^ 2 + v N p) := by
  rw [normalize ha.2, v]
  congr 1
  ring

/-- The cubic identity retains the signed third moment. -/
theorem raw_three (ha : 0 < a N p ∧ a N p < 1) (x : ℝ) :
    (x - t N p * a N p) ^ 3 + a N p / (1 - a N p) * (x + t N p * (1 - a N p)) ^ 3 =
      (1 - a N p)⁻¹ * (x ^ 3 + 3 * x * v N p + c N p) := by
  rw [normalize ha.2, v, c]
  congr 1
  ring

/-- Exact fourth moment with the local constant kept separate. -/
theorem raw_four (ha : 0 < a N p ∧ a N p < 1) (x : ℝ) :
    (x - t N p * a N p) ^ 4 + a N p / (1 - a N p) * (x + t N p * (1 - a N p)) ^ 4 =
      (1 - a N p)⁻¹ * (x ^ 4 + 6 * x ^ 2 * v N p + 4 * x * c N p +
        t N p ^ 4 * a N p * (1 - a N p) * (1 - 3 * a N p * (1 - a N p))) := by
  rw [normalize ha.2, v, c]
  congr 1
  ring

/-- The fourth moment leaves room for three times the squared local variance. -/
theorem fourth_le (ha : 0 < a N p ∧ a N p < 1) :
    t N p ^ 4 * a N p * (1 - a N p) * (1 - 3 * a N p * (1 - a N p)) ≤
      k N p - 3 * (v N p) ^ 2 := by
  have h : 0 ≤ t N p ^ 4 * a N p := mul_nonneg (by positivity) ha.1.le
  unfold k v
  linarith only [mul_nonneg h ha.1.le]

end Article169.M52
