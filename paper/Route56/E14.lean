import Route55.D12
import Route55.D13
import Route55.L14
import Route55.L15

/-! Price each late prime at the sieve level of its own band. The high sector
is shared by the top charge and the off-diagonal count. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
open scoped Classical

namespace Article169.BE14
open Finset Thin Tables

variable {N i : ℕ}

/-- An unconditional bound for one band, excluding divisors of the target. -/
theorem band_upper (hn : threshold ≤ N) (he : Even N) (hi : i < 16) :
    J12a.bandCount N i ≤ (Ux14.price i * BL14.cap i) * H N := by
  have hp : 0 ≤ Ux14.price i := by
    interval_cases i <;> norm_num [Ux14.price, List.getD]
  simp only [J12a.bandCount, BD13.count_eq]
  calc
    _ ≤ (∑ q ∈ J12a.band N i, 1 / ((q : ℝ) - 1)) * (Ux14.price i * H N) := by
      rw [sum_mul]
      refine sum_le_sum fun q hq => ?_
      have ht : q ∈ latePrimes N := (mem_filter.mp (mem_filter.mp hq).1).1
      refine (Ux14.row_upper hn he ht).trans_eq ?_
      rw [(mem_filter.mp hq).2]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (BL14.band_mass hn hi).le
      (mul_nonneg hp (P13.hpos (above hn)).le)).trans_eq (by ring)

/-- Transpose an arbitrary nonnegative schedule before bounding the first moment. -/
theorem weighted_moment (hn : threshold ≤ N) (he : Even N)
    (w : ℕ → ℝ) (hw : ∀ i < 16, 0 ≤ w i) :
    (∑ q ∈ latePrimes N, w (level N q) * S14.count N q) ≤
      (∑ i ∈ range 16, w i * (Ux14.price i * BL14.cap i)) * H N := by
  rw [← BD13.by_level hn w, sum_mul]
  refine sum_le_sum fun i hi => ?_
  have h := mem_range.mp hi
  rw [mul_assoc (w i) (Ux14.price i * BL14.cap i)]
  exact mul_le_mul_of_nonneg_left (band_upper hn he h) (hw i h)

theorem numeric :
    (∑ i ∈ range 16, Ux14.price i * BL14.cap i) = 126.4432746222501319 := by
  norm_num [sum_range_succ, Ux14.price, BL14.cap, List.getD]

/-- The unweighted moment includes all late primes, even those dividing the target. -/
theorem moment (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ latePrimes N, S14.count N q) ≤ 126.4432746222501319 * H N := by
  simpa only [one_mul, numeric] using weighted_moment hn he (fun _ => 1) (fun _ _ => zero_le_one)

/-- Joint estimate using the high-sector bound from BD12. -/
theorem improved_bd12 (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 1750.409828 * H N := by
  exact (BL12.aggregate hn (moment hn he) (BD12.high_upper hn he)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

/-- The smooth harmonic pairs give a smaller high-sector charge. -/
theorem improved (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 1602.493028 * H N := by
  exact (BL12.aggregate hn (moment hn he) (BL15.wide hn he)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

open Angle Pricing

/-- The same estimate in the original charge sums. -/
theorem improved_sum (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ Ico 3 8, reduced N (charge N) i) +
      (∑ i ∈ range 19, ∑ q ∈ live N, charge N i (N-q)) +
      18 * (OffDiagonal.count N : ℝ) ≤ 1602.493028 * H N := by
  rw [V19.payment_eq_three]
  have h := Five.total_eq N
  unfold Five.total Five.fees at h
  rw [sub_left_inj] at h
  rw [h]
  exact improved hn he

end Article169.BE14
