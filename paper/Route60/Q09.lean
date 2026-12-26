import Route60.Base60

/-! Exact shift on the full signed sum. The short complements are charged
at their own prices, with the logarithmic gain retained on every anchor. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.BQ09
open Finset Anchor57 BM19 Base59 Base60 Shift59

variable {N : ℕ}

/-- Split a uniform shift between the long and short complements at every rank. -/
theorem shift_split (N : ℕ) (v : ℝ) :
    shiftedNet N v + (∑ p ∈ Band59.short N, (boosted N p + v)) =
      pureMass N + v * ((Base59.single N).card : ℝ) := by
  rw [Shift59.identity N v, sum_add_distrib, sum_const, nsmul_eq_mul, Band59.take,
    mul_comm _ v, add_comm (shiftedNet N v)]

/-- The payment outside the anchor and the anchor's logarithmic gap exhaust the deficit. -/
theorem single_balance (N : ℕ) :
    pureMass N + debit N + logGain N = 0.283 * ((Base59.single N).card : ℝ) := by
  rw [pureMass, debit, logGain, ← sum_add_distrib, ← sum_add_distrib,
    mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hc, hk⟩ := mem_filter.mp hp
  obtain ⟨hv, he⟩ := mem_inter.mp hc
  have hlt := (Exceptions.conditions he (mem_filter.mp hv).2).2.1
  obtain ⟨r, hr⟩ := card_eq_one.mp hk
  have hm : r ∈ start N p := by simp [hr]
  rw [boosted, hk, Nat.cast_one, one_mul, Base57.cost, rest,
    sum_sdiff_eq_sub (start_subset hlt), hr, sum_singleton, sum_singleton, start_pay hm]
  ring

/-- Exact accounting for the signed long sum at shift 0.2945. -/
theorem exact_F (N : ℕ) :
    shiftedNet N 0.2945 + debit N + logGain N +
      (∑ p ∈ Band59.short N, (boosted N p + 0.2945)) =
        0.5775 * ((Base59.single N).card : ℝ) := by
  linarith only [shift_split N 0.2945, single_balance N]

/-- Keep the exact lower endpoint of the first band in the short contribution. -/
theorem upper_sharp (hn : threshold ≤ N) :
    shiftedNet N 0.2945 + debit N + logGain N +
      (0.4725 + 100 / 1149) * ((Band59.short N).card : ℝ) ≤
        0.5775 * ((Base59.single N).card : ℝ) := by
  rw [← exact_F N]
  refine add_le_add le_rfl ?_
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp ↦ ?_
  linarith only [(Band59.price hn hp).1]

/-- Rounded short coefficient for the actual signed sum. -/
theorem upper (hn : threshold ≤ N) :
    shiftedNet N 0.2945 + debit N + logGain N + 0.55953 * ((Band59.short N).card : ℝ) ≤
      0.5775 * ((Base59.single N).card : ℝ) := by
  refine le_trans ?_ (upper_sharp hn)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

end Article169.BQ09
