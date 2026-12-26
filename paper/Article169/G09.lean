import Article169.Band

/-! Exact loss from the tariff floor and the negative part of the quadratic test. -/
noncomputable section
set_option autoImplicit false
namespace Article169.G09
open Finset Band Thin
variable {N p q D : ℕ} {w : Finset ℕ → ℝ}

/-- The unused part of the tariff on singleton late hits. -/
def gap (N p : ℕ) : ℝ :=
  ∑ q ∈ latePrimes N, if p ∈ solo N q then
    max 9 (V20.debit (Tables.level N q)) - V20.debit (Tables.level N q) else 0

theorem gap_nonneg (N p : ℕ) : 0 ≤ gap N p :=
  sum_nonneg fun _ _ => ite_nonneg (sub_nonneg.mpr (le_max_right _ _)) le_rfl

private theorem nine (N q : ℕ) : 9 ≤ tariff N q := by
  unfold tariff
  split
  · norm_num
  · exact le_max_left _ _

private theorem solo_iff (hp : p ∈ Sift.pool N) (hq : q ∈ latePrimes N) :
    p ∈ solo N q ↔ points N p = {q} := by
  rw [solo, mem_filter, and_iff_right hp]
  constructor
  · rintro ⟨hd, he⟩
    ext r
    rw [points, mem_filter, mem_singleton]
    exact ⟨fun h => by_contra fun hne => he r (mem_erase.mpr ⟨hne, h.1⟩) h.2,
      fun e => e.symm ▸ ⟨(mem_sdiff.mp hq).1, hd⟩⟩
  · intro h
    have hm : q ∈ points N p := by simp [h]
    refine ⟨(mem_filter.mp hm).2, fun r hr hd => ?_⟩
    have hr' : r ∈ points N p := mem_filter.mpr ⟨(mem_erase.mp hr).2, hd⟩
    exact (mem_erase.mp hr).1 (mem_singleton.mp (h ▸ hr' : r ∈ ({q} : Finset ℕ)))

/-- Only zero hits or one late hit can have positive charge. -/
theorem pay_eq (hp : p ∈ Sift.pool N) :
    pay N p = max (charge N p) 0 + gap N p := by
  have hw : p ∈ whole N ↔ points N p = ∅ := by
    rw [whole, K05.base, mem_filter, and_iff_right hp, points, filter_eq_empty_iff]
  have ht : (∑ q ∈ latePrimes N, ((if p ∈ solo N q then value N q else 0) -
      (if p ∈ solo N q then max 9 (V20.debit (Tables.level N q)) -
        V20.debit (Tables.level N q) else 0))) =
      ∑ q ∈ latePrimes N, if points N p = {q} then 18 - tariff N q else 0 := by
    refine sum_congr rfl fun q hq => ?_
    have hlow : ¬ q < Cut.low N := fun h => (mem_sdiff.mp hq).2
      (mem_filter.mpr ⟨mem_range.mpr h, (mem_filter.mp (mem_sdiff.mp hq).1).2⟩)
    simp only [solo_iff hp hq, value, tariff, ite_eq_right hlow]
    split <;> ring
  rw [← sub_eq_iff_eq_add, pay, gap, add_sub_assoc, ← sum_sub_distrib, ht]
  simp only [hw, charge]
  by_cases h0 : points N p = ∅
  · simp [h0]
  rw [ite_eq_right h0, zero_add]
  by_cases h1 : (points N p).card = 1
  · obtain ⟨q, he⟩ := card_eq_one.mp h1
    have hm : q ∈ points N p := by simp [he]
    have hq := (mem_filter.mp hm).1
    rw [he, sum_singleton]
    simp only [singleton_inj, eq_comm (a := q), sum_ite_eq']
    have hlate : q ∈ latePrimes N ↔ ¬ q < Cut.low N := by
      simp only [latePrimes, mem_sdiff, hq, true_and]
      simp only [primes, mem_filter, mem_range, (mem_filter.mp hq).2, and_true]
    simp only [hlate, tariff]
    split
    ·
      exact (max_eq_left (sub_nonneg.mpr (max_le (by norm_num)
        ((V20.debit_bounds _).2.trans (by norm_num))))).symm
    · rename_i h
      rw [ite_eq_left (not_not.mp h)]
      norm_num
  have hz : 0 < (points N p).card := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
  have hs : (∑ _ ∈ points N p, (9 : ℝ)) ≤ ∑ q ∈ points N p, tariff N q :=
    sum_le_sum fun q _ => nine N q
  rw [sum_const, nsmul_eq_mul] at hs
  have hc : (2 : ℝ) ≤ (points N p).card := by exact_mod_cast (show 2 ≤ (points N p).card by omega)
  rw [max_eq_right (by linarith only [hs, hc])]
  exact sum_eq_zero fun q _ => ite_eq_right fun he => h1 (by rw [he, card_singleton])

/-- Positive charge excludes every divisor below the lower cutoff. -/
theorem test_one (hn : threshold ≤ N) (hD : 1 ≤ D) (hw : w ∅ = 1)
    (hc : 0 < charge N p) : test N D w p = 1 := by
  have hz : Cut.low N ≤ highStart N :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N from le_trans (by decide) (above hn)))
      (by norm_num [Sift.ordinary] : Sift.ordinary ≤ (0.2945 : ℝ)))
  rw [test, sum_eq_single_of_mem ∅ (Y15.empty_mem _ hD)]
  · simp [hw, Band.indicator, Sift.modulus]
  intro t ht hne
  obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨hl, hpr⟩ := mem_filter.mp (Y15.allowed ht hq)
  have hlt := mem_range.mp hl
  have hd : ¬ Sift.modulus t ∣ N-p := by
    intro h
    have hm : q ∈ points N p := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (hlt.trans_le hz), hpr⟩,
        dvd_trans (dvd_prod_of_mem (fun r => r) hq) h⟩
    have hs := single_le_sum (f := tariff N)
      (fun r _ => (by norm_num : (0 : ℝ) ≤ 9).trans (nine N r)) hm
    rw [show tariff N q = 18 from ite_eq_left hlt] at hs
    exact hc.not_ge (sub_nonpos.mpr hs)
  rw [Band.indicator, ite_eq_right hd, mul_zero]

/-- Exact decomposition of the slack into the singleton gap and the negative charge. -/
theorem pointwise_exact (hn : threshold ≤ N) (hp : p ∈ Sift.pool N)
    (hD : 1 ≤ D) (hw : w ∅ = 1) :
    charge N p * (test N D w p)^2 + gap N p +
      max (-charge N p) 0 * (test N D w p)^2 = pay N p := by
  rw [pay_eq hp]
  rcases le_or_gt (charge N p) 0 with hc | hc
  · rw [max_eq_right hc, max_eq_left (neg_nonneg.mpr hc)]
    ring
  · rw [test_one hn hD hw hc, max_eq_left hc.le, max_eq_right (neg_nonpos.mpr hc.le)]
    ring

theorem pointwise_gap (hn : threshold ≤ N) (hp : p ∈ Sift.pool N)
    (hD : 1 ≤ D) (hw : w ∅ = 1) :
    charge N p * (test N D w p)^2 + gap N p ≤ pay N p :=
  (le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (sq_nonneg _))).trans_eq
    (pointwise_exact hn hp hD hw)

theorem pointwise (hn : threshold ≤ N) (hp : p ∈ Sift.pool N)
    (hD : 1 ≤ D) (hw : w ∅ = 1) :
    charge N p * (test N D w p)^2 ≤ pay N p :=
  (le_add_of_nonneg_right (gap_nonneg N p)).trans (pointwise_gap hn hp hD hw)

/-- The singleton saving may be retained after summing over the pool. -/
theorem minor_gap (hn : threshold ≤ N) (hD : 1 ≤ D) (hw : w ∅ = 1) :
    minor N D w + (∑ p ∈ Sift.pool N, gap N p) ≤ ∑ p ∈ Sift.pool N, pay N p := by
  rw [minor, ← sum_add_distrib]
  exact sum_le_sum fun _ hp => pointwise_gap hn hp hD hw

end Article169.G09
