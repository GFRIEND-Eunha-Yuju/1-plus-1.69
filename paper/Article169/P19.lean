import Article169.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.P19

def triW (N p : ℕ) : ℝ := Real.log p * ((N : ℝ) - p) / N

def quadW (N p : ℕ) : ℝ := Real.log p * (((N : ℝ) - p) / N) * ((p : ℝ) / N)

private theorem factors {N p : ℕ} (hN : 4 ≤ N) (hp : p ∈ primes N) :
    0 ≤ Real.log p ∧ Real.log p ≤ Real.log N ∧
    0 ≤ (p : ℝ) / N ∧ (p : ℝ) / N ≤ 1 ∧
    ((N : ℝ) - p) / N = 1 - (p : ℝ) / N := by
  obtain ⟨hr, hprime⟩ := Finset.mem_filter.mp hp
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hprime.one_le
  have hle : (p : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hr).le
  exact ⟨Real.log_nonneg hp1, Real.log_le_log (lt_of_lt_of_le zero_lt_one hp1) hle,
    div_nonneg (Nat.cast_nonneg p) hpos.le, (div_le_one hpos).mpr hle,
    by rw [sub_div, div_self hpos.ne']⟩

theorem weight {N : ℕ} (hN : 4 ≤ N) :
    ∀ p ∈ primes N, 0 ≤ triW N p ∧ triW N p ≤ Real.log N := by
  intro p hp
  obtain ⟨hlog, hle, hx, hx1, heq⟩ := factors hN hp
  unfold triW
  rw [mul_div_assoc, heq]
  exact ⟨mul_nonneg hlog (sub_nonneg.mpr hx1),
    (mul_le_of_le_one_right hlog (sub_le_self _ hx)).trans hle⟩

theorem quad {N : ℕ} (hN : 4 ≤ N) :
    ∀ p ∈ primes N, 0 ≤ quadW N p ∧ quadW N p ≤ Real.log N / 4 := by
  intro p hp
  obtain ⟨hlog, hle, hx, hx1, heq⟩ := factors hN hp
  unfold quadW
  rw [heq, mul_assoc]
  have hq : (1 - (p : ℝ) / N) * ((p : ℝ) / N) ≤ 1 / 4 := by
    nlinarith only [sq_nonneg ((p : ℝ) / N - 1 / 2)]
  refine ⟨mul_nonneg hlog (mul_nonneg (sub_nonneg.mpr hx1) hx), ?_⟩
  calc
    _ ≤ Real.log p * (1 / 4) := mul_le_mul_of_nonneg_left hq hlog
    _ ≤ Real.log N * (1 / 4) := mul_le_mul_of_nonneg_right hle (by norm_num)
    _ = Real.log N / 4 := by ring

end Article169.P19
