import Article169.Deficit

/-! A finite lower bound for the sum of reciprocal squares of odd integers. -/

set_option autoImplicit false

namespace Article169.X07

def J : Finset ℕ := (Finset.range 80).image (fun i : ℕ ↦ 2 * i + 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem gain : (123 : ℝ) / 100 ≤ ∑ j ∈ J, 1 / (j : ℝ) ^ 2 := by
  rw [J, Finset.sum_image (by intro i _ k _ h; dsimp at h; omega)]
  norm_num [Finset.sum_range_succ]

theorem spec : ∀ j ∈ J, Odd j ∧ 0 < j ∧ Real.log (j : ℝ) ≤ 160 := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  have hi' := Finset.mem_range.mp hi
  refine ⟨⟨i, rfl⟩, by omega, ?_⟩
  have h : ((2 * i + 1 : ℕ) : ℝ) ≤ 160 := by
    exact_mod_cast (show 2 * i + 1 ≤ 160 by omega)
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans
    ((sub_le_self _ zero_le_one).trans h)

end Article169.X07
