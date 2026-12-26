import Article169.Band

/-! The normalized test and the sign of the charge on each divisor pattern. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.G02
open Finset Band Thin

variable {N D p q : ℕ} {w : Finset ℕ → ℝ}

theorem low_le_highStart (hn : threshold ≤ N) : Cut.low N ≤ highStart N := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from le_trans (by decide) (above hn))
  exact Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN
    (show Sift.ordinary ≤ 0.2945 by norm_num [Sift.ordinary]))

/-- Every prime divisor below the low cutoff would be a point outside the late band. -/
theorem no_low_dvd (hn : threshold ≤ N) (h : points N p ⊆ latePrimes N) :
    ∀ r ∈ primes (Cut.low N), ¬r ∣ N - p := by
  intro r hr hd
  obtain ⟨hlt, hpr⟩ := mem_filter.mp hr
  have hi : r ∈ primes (highStart N) :=
    mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hlt).trans_le (low_le_highStart hn)), hpr⟩
  exact (mem_sdiff.mp (h (mem_filter.mpr ⟨hi, hd⟩))).2 hr

/-- Only the empty support contributes on the low sieve survivors. -/
theorem test_of_base (hp : p ∈ K05.base N (Cut.low N)) (hd : 1 ≤ D) (hw : w ∅ = 1) :
    test N D w p = 1 := by
  rw [test, sum_eq_single_of_mem ∅ (Y15.empty_mem _ hd)]
  · simp [hw, indicator, Sift.modulus]
  intro t ht hne
  obtain ⟨r, hr⟩ := nonempty_iff_ne_empty.mpr hne
  have h : ¬Sift.modulus t ∣ N - p := fun hdiv ↦
    (mem_filter.mp hp).2 r (Y15.allowed ht hr) (dvd_trans (dvd_prod_of_mem (fun i ↦ i) hr) hdiv)
  simp [indicator, h]

theorem test_eq_one (hn : threshold ≤ N) (hp : p ∈ Sift.pool N) (hd : 1 ≤ D) (hw : w ∅ = 1)
    (h : points N p = ∅ ∨ ∃ q ∈ latePrimes N, points N p = {q}) : test N D w p = 1 := by
  refine test_of_base (mem_filter.mpr ⟨hp, no_low_dvd hn ?_⟩) hd hw
  rcases h with he | ⟨q, hq, he⟩
  · rw [he]
    exact empty_subset _
  · rwa [he, singleton_subset_iff]

theorem tariff_bounds (N q : ℕ) : 9 ≤ tariff N q ∧ tariff N q ≤ 18 := by
  unfold tariff
  split
  · norm_num
  exact ⟨le_max_left _ _, max_le (by norm_num)
    ((V20.debit_bounds _).2.trans (by norm_num))⟩

theorem charge_nonpos_of_two (h : 2 ≤ (points N p).card) : charge N p ≤ 0 := by
  have hl : (∑ _ ∈ points N p, (9 : ℝ)) ≤ ∑ r ∈ points N p, tariff N r :=
    sum_le_sum fun r _ ↦ (tariff_bounds N r).1
  rw [sum_const, nsmul_eq_mul] at hl
  unfold charge
  linarith only [hl, show (2 : ℝ) ≤ (points N p).card by exact_mod_cast h]

/-- One low point exhausts the full charge, even if there are other points. -/
theorem charge_nonpos_of_low (hq : q ∈ points N p) (hl : q < Cut.low N) : charge N p ≤ 0 := by
  have h := single_le_sum (f := tariff N) (fun r _ ↦
    le_trans (by norm_num : (0 : ℝ) ≤ 9) (tariff_bounds N r).1) hq
  rw [tariff, ite_eq_left hl] at h
  exact sub_nonpos.mpr h

theorem charge_singleton_low (h : points N p = {q}) (hl : q < Cut.low N) : charge N p = 0 := by
  rw [charge, h, sum_singleton, tariff, ite_eq_left hl, sub_self]

end Article169.G02
