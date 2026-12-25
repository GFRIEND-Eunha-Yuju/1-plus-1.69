import Article169.Progressions

/-! Finite loss of the Euler density in the pooled main term. -/

namespace Article169.U09

open Sift Q11

/-- The finite union bound for a product of complementary factors. -/
theorem prod_bounds {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) ∧ (∏ i ∈ s, (1 - f i)) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs := fun j (hj : j ∈ s) => hf j (Finset.mem_insert_of_mem hj)
    obtain ⟨hl, hu⟩ := ih hs
    have hi0 := (hf i (Finset.mem_insert_self i s)).1
    have h0 : 0 ≤ ∏ j ∈ s, (1 - f j) :=
      Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hs j hj).2
    rw [Finset.sum_insert hi, Finset.prod_insert hi, sub_mul, one_mul,
      add_comm (f i), ← sub_sub]
    exact ⟨sub_le_sub hl (mul_le_of_le_one_right hi0 hu),
      (sub_le_self _ (mul_nonneg hi0 h0)).trans hu⟩

theorem small_mono (N : ℕ) : Monotone (small N) := by
  intro y z hyz p hp
  obtain ⟨hm, hlt, hnd⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hm, hlt.trans_le hyz, hnd⟩

theorem density_split (N : ℕ) {y z : ℝ} (hyz : y ≤ z) :
    density (small N z) = density (small N y) * density (small N z \ small N y) := by
  unfold density
  rw [mul_comm, Finset.prod_sdiff (small_mono N hyz)]

private theorem tail_bounds (N : ℕ) (y z : ℝ) :
    1 - ∑ p ∈ small N z \ small N y, 1 / ((p : ℝ) - 1) ≤
      density (small N z \ small N y) ∧ density (small N z \ small N y) ≤ 1 := by
  apply prod_bounds _ (fun p : ℕ => 1 / ((p : ℝ) - 1))
  intro p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (is_prime N z p (Finset.mem_sdiff.mp hp).1).two_le
  have hd : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have hd0 := zero_lt_one.trans_le hd
  exact ⟨div_nonneg zero_le_one hd0.le, (div_le_one hd0).mpr hd⟩

/-- Only the new primes contribute to the loss. The sum need not be below one. -/
theorem density_lower {N : ℕ} (he : Even N) {y z : ℝ} (hyz : y ≤ z) :
    density (small N y) * (1 - ∑ p ∈ small N z \ small N y, 1 / ((p : ℝ) - 1)) ≤
      density (small N z) := by
  rw [density_split N hyz]
  exact mul_le_mul_of_nonneg_left (tail_bounds N y z).1 (positive_density he y).le

theorem density_antitone (N : ℕ) : Antitone fun z => density (small N z) := by
  intro y z hyz
  change density (small N z) ≤ density (small N y)
  rw [density_split N hyz]
  exact mul_le_of_le_one_right (density_nonneg _ (is_prime N y)) (tail_bounds N y z).2

end Article169.U09
