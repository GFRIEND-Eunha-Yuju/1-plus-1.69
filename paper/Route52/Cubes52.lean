import Route52.L01
import Route52.L02
import Route52.L19

/-! A rectangle of ordered prime pairs inside the rank-three rows. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Classical

namespace Article169.Cubes52
open Finset Real

variable {N r : ℕ} {a b : ℝ}

/-- First primes below the common boundary. -/
def firstBox (N : ℕ) := primes (Cut.z N 0.31) \ primes (Thin.highStart N)

/-- Second primes starting at the common boundary. -/
def secondBox (N : ℕ) := primes (Cut.z N 0.34499) \ primes (Cut.z N 0.31)

/-- The first box lies strictly below the cube root. -/
theorem first_subset (hn : threshold ≤ N) : firstBox N ⊆ G14.outer N := by
  intro r hr
  obtain ⟨hp, hl, hu⟩ := L01.mem_interval.mp
    (show r ∈ primes (Cut.z N 0.31) \ primes (Cut.z N 0.2945) from hr)
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hrN : r < N := by
    exact_mod_cast hu.trans_le (rpow_le_self_of_one_le hN.le (by norm_num))
  have hc : (r : ℝ)^3 < N := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg r) hu.le 3).trans_lt ?_
    rw [pow_succ, sq, ← rpow_add h0, ← rpow_add h0]
    exact (rpow_lt_rpow_of_exponent_lt hN
      (by norm_num : (0.31 : ℝ) + 0.31 + 0.31 < 1)).trans_eq (rpow_one _)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hrN, hp⟩, Nat.ceil_le.mpr hl,
    by exact_mod_cast hc⟩

/-- The shared boundary gives strict ordering, and the upper exponents sum to 0.99998. -/
theorem second_subset (hn : threshold ≤ N) (hr : r ∈ firstBox N) :
    secondBox N ⊆ (G14.middle N r).filter
      (fun q => (r : ℝ) * (q : ℝ)^2 ≤ (N : ℝ) ^ (0.99999 : ℝ)) := by
  intro q hq
  have hu := (L01.mem_interval.mp
    (show r ∈ primes (Cut.z N 0.31) \ primes (Cut.z N 0.2945) from hr)).2.2
  obtain ⟨hp, hl, hv⟩ := L01.mem_interval.mp
    (show q ∈ primes (Cut.z N 0.34499) \ primes (Cut.z N 0.31) from hq)
  have hrq : r < q := by exact_mod_cast hu.trans_le hl
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hsize : (r : ℝ) * (q : ℝ)^2 ≤ (N : ℝ) ^ (0.99999 : ℝ) := by
    refine (mul_le_mul hu.le (pow_le_pow_left₀ (Nat.cast_nonneg q) hv.le 2)
      (sq_nonneg _) (by positivity)).trans ?_
    rw [sq, ← rpow_add h0, ← rpow_add h0]
    exact rpow_le_rpow_of_exponent_le hN.le (by norm_num)
  exact mem_filter.mpr ⟨L02.mem_middle hn (first_subset hn hr) hp hrq hsize, hsize⟩

/-- Two positive terms of the logarithm series suffice for both intervals. -/
private theorem prime_mass (hn : threshold ≤ N) (ha : 0.2945 ≤ a) (hab : a ≤ b) :
    let t := (b - a) / (b + a)
    2 * (t + t^3 / 3) - 1 / 10^10 ≤
      ∑ p ∈ primes (Cut.z N b) \ primes (Cut.z N a), 1 / (p : ℝ) := by
  intro t
  have ha0 : 0 < a := by linarith only [ha]
  have hb0 := ha0.trans_le hab
  have hsum := add_pos hb0 ha0
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hab) hsum.le
  have ht' : t < 1 := (div_lt_one hsum).mpr (by linarith only [ha0])
  have he : (1+t)/(1-t) = b/a := by
    rw [div_eq_iff (by linarith only [ht'] : 1-t ≠ 0)]
    unfold t
    field_simp
    ring
  have hlog := Real.sum_range_le_log_div ht ht' 2
  rw [he] at hlog
  norm_num [sum_range_succ] at hlog
  have hL := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [hL]
  have herr : 8 / (a * log N) ≤ 1 / 10^10 := by
    rw [div_le_div_iff₀ (mul_pos ha0 hl) (by norm_num)]
    linarith only [hL, mul_le_mul_of_nonneg_right ha hl.le]
  refine le_trans ?_ (L19.power_lower (above hn) ha0 hab
    (R51.three_le_z hn (by linarith only [ha])))
  linarith only [herr, hlog]

/-- Multiplying the two reciprocal sums retains the entire rectangle. -/
theorem box_lower (hn : threshold ≤ N) :
    0.0987 < ∑ r ∈ firstBox N, ∑ q ∈ secondBox N, 18 / ((r : ℝ) * q) := by
  have hr : 0.05129 ≤ ∑ r ∈ firstBox N, 1 / (r : ℝ) := by
    refine le_trans ?_ (prime_mass (a := 0.2945) (b := 0.31) hn le_rfl (by norm_num))
    norm_num
  have hq : 0.10694 ≤ ∑ q ∈ secondBox N, 1 / (q : ℝ) := by
    refine le_trans ?_ (prime_mass (a := 0.31) (b := 0.34499) hn (by norm_num) (by norm_num))
    norm_num
  calc
    (0.0987 : ℝ) < 18 * 0.05129 * 0.10694 := by norm_num
    _ ≤ 18 * (∑ r ∈ firstBox N, 1 / (r : ℝ)) * ∑ q ∈ secondBox N, 1 / (q : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hq (by norm_num)
        (mul_nonneg (by norm_num) ((by norm_num : (0 : ℝ) ≤ 0.05129).trans hr))
    _ = _ := by
      rw [mul_assoc, sum_mul, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, mul_sum]
      refine sum_congr rfl fun q _ => ?_
      simp only [div_eq_mul_inv, one_mul, mul_inv, mul_assoc]

/-- The product restriction still admits the full contribution of the rectangle. -/
theorem restricted_lower (hn : threshold ≤ N) :
    0.0987 < ∑ r ∈ G14.outer N, ∑ q ∈ (G14.middle N r).filter
      (fun q : ℕ => (r : ℝ) * (q : ℝ)^2 ≤ (N : ℝ) ^ (0.99999 : ℝ)),
        18 / ((r : ℝ) * q) := by
  refine (box_lower hn).trans_le ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (first_subset hn)
    (fun _ _ _ => sum_nonneg fun _ _ => by positivity))
  exact sum_le_sum fun _ hr => sum_le_sum_of_subset_of_nonneg (second_subset hn hr)
    (fun _ _ _ => by positivity)

/-- The requested lower bound on the restricted ordered rows. -/
theorem lower (hn : threshold ≤ N) :
    0.06 < ∑ r ∈ G14.outer N, ∑ q ∈ (G14.middle N r).filter
      (fun q : ℕ => (r : ℝ) * (q : ℝ)^2 ≤ (N : ℝ) ^ (0.99999 : ℝ)),
        18 / ((r : ℝ) * q) :=
  lt_trans (by norm_num) (restricted_lower hn)

/-- Removing the product restriction can only increase the sum. -/
theorem full_lower (hn : threshold ≤ N) :
    0.06 < ∑ r ∈ G14.outer N, ∑ q ∈ G14.middle N r, 18 / ((r : ℝ) * q) := by
  refine (lower hn).trans_le (sum_le_sum fun _ _ => ?_)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

end Article169.Cubes52
