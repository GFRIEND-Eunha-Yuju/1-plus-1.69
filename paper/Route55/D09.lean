import Route55.Duo55
import Route55.L09

/-! Support bounds for the four singleton sieve levels. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace Article169.BD09
open Finset Real
open Range52 (edge)

variable {N : ℕ}

/-- The exponent of the sieve level assigned to a singleton label. -/
def power (i : ℕ) : ℝ :=
  if i < 1 then 0.39 else if i < 5 then 0.34 else if i < 12 then 0.262 else 0.20539

theorem ordinary_le_power (i : ℕ) : Sift.ordinary ≤ power i := by
  unfold power
  split_ifs <;> norm_num [Sift.ordinary]

/-- The largest sum occurs at the upper edge of label fifteen. -/
theorem edge_add_power {i : ℕ} (hi : i < 16) :
    edge (i+1) + power i ≤ 0.49989 := by
  interval_cases i <;> norm_num [Range52.edge, Tables.edges, List.getD, power]

/-- The upper edge of each band is excluded, so the common bound is strict. -/
theorem single_size_sharp (hn : threshold ≤ N) {i q : ℕ} (hi : i < 16)
    (hq : q ∈ J12a.band N i) :
    (q : ℝ) * Kernel53.level N Sift.ordinary ((N : ℝ)^(power i)) <
      (N : ℝ)^(0.49989 : ℝ) := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hq' : q < Cut.z N (edge (i+1)) :=
    mem_range.mp (mem_filter.mp (mem_sdiff.mp (BL09.band_subset hn hi hq)).1).1
  have hu : (q : ℝ) < (N : ℝ)^(edge (i+1)) := Nat.lt_ceil.mp hq'
  rw [Kernel53.level, Core53.z, max_eq_right
    (rpow_le_rpow_of_exponent_le hN.le (ordinary_le_power i))]
  refine (mul_lt_mul_of_pos_right hu (rpow_pos_of_pos h0 (power i))).trans_le ?_
  rw [← rpow_add h0]
  exact rpow_le_rpow_of_exponent_le hN.le (edge_add_power hi)

/-- The singleton levels fit the support required for the signed estimate. -/
theorem single_size (hn : threshold ≤ N) {i q : ℕ} (hi : i < 16)
    (hq : q ∈ J12a.band N i) :
    (q : ℝ) * Kernel53.level N Sift.ordinary ((N : ℝ)^(power i)) ≤
      (N : ℝ)^(0.499899 : ℝ) := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  exact (single_size_sharp hn hi hq).le.trans
    (rpow_le_rpow_of_exponent_le hN.le (by norm_num))

end Article169.BD09
