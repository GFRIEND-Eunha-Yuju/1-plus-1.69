import Route59.Base59

/-! Split the clean boosted sum by anchor count before testing any signs.
Only the short complements in the single-anchor sum need a positive-part bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.BP09
open Finset Anchor57 BM19 Base59

variable {N : ℕ}

private theorem cap {s : Finset ℕ} (hs : s ⊆ V20.survivors N) :
    (∑ p ∈ s, boosted N p) ≤ 0.283 * (s.card : ℝ) := by
  calc
    _ ≤ ∑ _p ∈ s, (0.283 : ℝ) := sum_le_sum fun _ hp ↦ boosted_le (hs hp)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

private theorem split_clean (N : ℕ) :
    (∑ p ∈ Base57.clean N, boosted N p) = pureMass N + multi N := by
  rw [pureMass, Base59.single, multi, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases h : (start N p).card = 1
  · simp [h]
  by_cases hm : 2 ≤ (start N p).card
  · simp [h, hm]
  have hz : (start N p).card = 0 := by omega
  simp [boosted, hz]

/-- Outside the clean set the uniform cap costs at most the exceptional allowance. -/
theorem clean (hn : threshold ≤ N) :
    Base58.bonus N ≤ Base59.pureMass N + Base59.multi N + 0.566 * (H N / 10^150) := by
  have hc : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have he := (cap (s := V20.survivors N \ Base57.clean N) sdiff_subset).trans
    (mul_le_mul_of_nonneg_left (BN09.exceptional_card hn) (by norm_num))
  rw [sum_sdiff_eq_sub hc, split_clean, ← mul_assoc,
    show (0.283 : ℝ) * 2 = 0.566 by norm_num] at he
  exact sub_le_iff_le_add'.mp he

/-- All single-anchor terms of rank at least three keep their signed weight in the net. -/
theorem account (hn : threshold ≤ N) :
    Base59.pureMass N ≤ 0.283 * (D b170 N : ℝ) + Base59.net N := by
  let short := (Base59.single N).filter fun p ↦
    (N-p).primeFactorsList.length < 3 ∧ 0 < boosted N p
  have hs : short ⊆ V20.survivors N := fun _ hp ↦
    (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have sub : short ⊆ (primes N).filter (fun p ↦ Fits b170 (N-p)) := by
    intro p hp
    obtain ⟨hsing, hl, hw⟩ := mem_filter.mp hp
    have hot : p ∈ Base58.hot N := mem_filter.mpr ⟨(mem_filter.mp hsing).1, hw⟩
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (hs hp)).1).1, BN09.hot_fits hn hot hl⟩
  have hc : (short.card : ℝ) ≤ D b170 N := Nat.cast_le.mpr (card_le_card sub)
  refine le_trans ?_ (add_le_add ((cap hs).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))) le_rfl)
  unfold pureMass short net
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  by_cases hl : 3 ≤ (N-p).primeFactorsList.length
  · simp [hl, not_lt_of_ge hl]
  rw [ite_eq_right hl, add_zero]
  by_cases hw : 0 < boosted N p
  · rw [ite_eq_left ⟨lt_of_not_ge hl, hw⟩]
  · rw [ite_eq_right (fun h ↦ hw h.2)]
    exact le_of_not_gt hw

end Article169.BP09
