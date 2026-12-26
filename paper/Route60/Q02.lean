import Route60.Base60

/-! Keep the original short charge and account for its compensation separately. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
open scoped Classical

namespace Article169.BQ02
open Finset Anchor57 Base57 Base59 Base60 BM19
variable {N p : ℕ}

theorem gain_nonneg (N p : ℕ) :
    0 ≤ ∑ q ∈ start N p, (0.105 - V04.size N q) :=
  sum_nonneg fun _ hq ↦ sub_nonneg.mpr (start_size hq).2.le

theorem logGain_nonneg (N : ℕ) : 0 ≤ logGain N :=
  sum_nonneg fun p _ ↦ gain_nonneg N p

/-- The identity holds even when the signed boosted weight is negative. -/
theorem point (hp : p ∈ Base59.single N) :
    boosted N p + (∑ q ∈ rest N p, pay N q) +
      (∑ q ∈ start N p, (0.105 - V04.size N q)) = 0.283 := by
  obtain ⟨hc,hk⟩ := mem_filter.mp hp
  obtain ⟨r,hr⟩ := card_eq_one.mp hk
  have ha : r ∈ start N p := by simp [hr]
  have hm := (mem_filter.mp (mem_inter.mp hc).1).2.1
  have hs := start_subset (show p < N by omega)
  rw [boosted,hk,Nat.cast_one,one_mul,cost,rest,sum_sdiff_eq_sub hs,hr,
    sum_singleton,sum_singleton,start_pay ha]
  ring

theorem mass_eq (N : ℕ) :
    pureMass N + debit N + logGain N = 0.283 * ((Base59.single N).card : ℝ) := by
  rw [pureMass,debit,logGain,← sum_add_distrib,← sum_add_distrib,
    mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hp ↦ point hp

/-- For every N the compensation is exactly the difference between the
short cap and the actual short mass. -/
theorem charge_eq (N : ℕ) :
    Base60.charge N + debit N + logGain N = 0.5775 * ((Base59.single N).card : ℝ) +
      (0.283 * ((Band59.short N).card : ℝ) - Band59.take N) := by
  unfold Base60.charge
  linarith only [mass_eq N,Shift59.identity N 0.2945]

/-- Above the article threshold the other factor of a short complement pays zero. -/
theorem short_eq (hn : threshold ≤ N) :
    0.283 * ((Band59.short N).card : ℝ) - Band59.take N =
      ∑ p ∈ Band59.short N, ∑ q ∈ start N p, (0.105 - V04.size N q) := by
  rw [Band59.take,mul_comm,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨r,_,_,_,_,hr,_,_,_,hb⟩ := Band59.structure_short hn hp
  rw [hr,sum_singleton,hb]
  ring

/-- Only the logarithmic gain on the long complements is left after compensation. -/
theorem long_eq (hn : threshold ≤ N) :
    Base60.charge N + debit N +
      (∑ p ∈ Shift59.long N, ∑ q ∈ start N p, (0.105 - V04.size N q)) =
      0.5775 * ((Base59.single N).card : ℝ) := by
  have h := charge_eq N
  rw [short_eq hn] at h
  have split : logGain N = (∑ p ∈ Band59.short N, ∑ q ∈ start N p, (0.105 - V04.size N q)) +
      ∑ p ∈ Shift59.long N, ∑ q ∈ start N p, (0.105 - V04.size N q) := by
    unfold logGain Band59.short Shift59.long
    simp only [← not_lt]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  linarith only [h,split]

theorem charge_debit_le (hn : threshold ≤ N) :
    Base60.charge N + debit N ≤ 0.5775 * ((Base59.single N).card : ℝ) := by
  rw [← long_eq hn]
  exact le_add_of_nonneg_right (sum_nonneg fun p _ ↦ gain_nonneg N p)

/-- The actual left endpoint gives a slightly smaller coefficient than 0.018. -/
theorem sharp (hn : threshold ≤ N) :
    Base60.charge N + debit N + logGain N ≤ 0.5775 * ((Base59.single N).card : ℝ) +
      (0.105 - 100/1149) * ((Band59.short N).card : ℝ) := by
  rw [charge_eq]
  exact add_le_add le_rfl (by linarith only [(Band59.bounds hn).1])

theorem charge_gain_le (hn : threshold ≤ N) :
    Base60.charge N + debit N + logGain N ≤ 0.5775 * ((Base59.single N).card : ℝ) +
      0.018 * ((Band59.short N).card : ℝ) :=
  (sharp hn).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by norm_num) (Nat.cast_nonneg _)))


end Article169.BQ02
