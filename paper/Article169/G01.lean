import Article169.Band

/-! Exact payment by the set of distinct prime divisors below the upper cutoff. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.G01
open Finset Band Thin Sift

variable {N p q : ℕ}

theorem mem_whole_iff (hp : p ∈ pool N) :
    p ∈ whole N ↔ points N p = ∅ := by
  rw [whole, K05.base, mem_filter, and_iff_right hp, points, filter_eq_empty_iff]

/-- Repeated powers of the same late prime contribute just one point. -/
theorem mem_solo_iff (hp : p ∈ pool N) (hq : q ∈ latePrimes N) :
    p ∈ solo N q ↔ points N p = {q} := by
  rw [solo, mem_filter, and_iff_right hp]
  constructor
  · rintro ⟨hd, hrest⟩
    ext r
    rw [points, mem_filter, mem_singleton]
    refine ⟨fun ⟨hr, hd'⟩ => by_contra fun h => hrest r (mem_erase.mpr ⟨h, hr⟩) hd', ?_⟩
    rintro rfl
    exact ⟨(mem_sdiff.mp hq).1, hd⟩
  · intro he
    have hmem : q ∈ points N p := he.symm ▸ mem_singleton_self q
    refine ⟨(mem_filter.mp hmem).2, ?_⟩
    intro r hr hd
    have h : r ∈ points N p := mem_filter.mpr ⟨(mem_erase.mp hr).2, hd⟩
    rw [he, mem_singleton] at h
    exact (mem_erase.mp hr).1 h

theorem pay_eq (hp : p ∈ pool N) :
    pay N p = (if points N p = ∅ then (18 : ℝ) else 0) +
      ∑ q ∈ latePrimes N, if points N p = {q} then value N q else 0 := by
  simp only [pay, mem_whole_iff hp]
  congr 1
  exact sum_congr rfl fun q hq => by simp only [mem_solo_iff hp hq]

theorem pay_empty (hp : p ∈ pool N) (he : points N p = ∅) : pay N p = 18 := by
  simp [pay_eq hp, he]

theorem pay_singleton (hp : p ∈ pool N) (hq : q ∈ latePrimes N)
    (he : points N p = {q}) : pay N p = value N q := by
  rw [pay_eq hp, he, sum_eq_single_of_mem q hq]
  · simp
  intro r _ hr
  simp [Ne.symm hr]

/-- This includes early singletons and all sets with at least two points. -/
theorem pay_zero (hp : p ∈ pool N) (hne : points N p ≠ ∅)
    (hs : ∀ q ∈ latePrimes N, points N p ≠ {q}) : pay N p = 0 := by
  rw [pay_eq hp, ite_eq_right hne, zero_add]
  exact sum_eq_zero fun q hq => ite_eq_right (hs q hq)

theorem pay_of_notMem_pool (hp : p ∉ pool N) : pay N p = 0 := by
  simp [pay, whole, K05.base, solo, hp]

theorem value_bounds (N q : ℕ) : 0 ≤ value N q ∧ value N q ≤ 18 := by
  obtain ⟨hl, hu⟩ := V20.debit_bounds (Tables.level N q)
  unfold value
  exact ⟨sub_nonneg.mpr (hu.trans (by norm_num)), sub_le_self _ hl⟩

/-- The payment bounds hold even outside the pool. -/
theorem pay_bounds (N p : ℕ) : 0 ≤ pay N p ∧ pay N p ≤ 18 := by
  by_cases hp : p ∈ pool N
  · by_cases he : points N p = ∅
    · rw [pay_empty hp he]
      norm_num
    by_cases hs : ∃ q ∈ latePrimes N, points N p = {q}
    · obtain ⟨q, hq, h⟩ := hs
      rw [pay_singleton hp hq h]
      exact value_bounds N q
    rw [pay_zero hp he (fun q hq h => hs ⟨q, hq, h⟩)]
    norm_num
  rw [pay_of_notMem_pool hp]
  norm_num

theorem pay_nonneg (N p : ℕ) : 0 ≤ pay N p := (pay_bounds N p).1

theorem pay_le (N p : ℕ) : pay N p ≤ 18 := (pay_bounds N p).2

end Article169.G01
