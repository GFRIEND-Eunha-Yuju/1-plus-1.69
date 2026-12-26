import Article169.Band
import Article169.F06
import Article169.F09
import Article169.F10
import Article169.F11

/-! Exact payment for complements with at most one distinct low prime factor. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.G07
open Finset Band Thin

variable {N p q : ℕ}

theorem pay_whole (hp : p ∈ whole N) : pay N p = 18 := by
  rw [pay, ite_eq_left hp, sum_eq_zero, add_zero]
  intro q hq
  exact ite_eq_right fun hs ↦
    (mem_filter.mp hp).2 q (mem_sdiff.mp hq).1 (mem_filter.mp hs).2.1

/-- The unique late prime contributes once, regardless of its multiplicity. -/
theorem pay_solo (hq : q ∈ latePrimes N) (hp : p ∈ solo N q) : pay N p = value N q := by
  obtain ⟨_, hd, hrest⟩ := mem_filter.mp hp
  have hw : p ∉ whole N := fun h ↦ (mem_filter.mp h).2 q (mem_sdiff.mp hq).1 hd
  rw [pay, ite_eq_right hw, zero_add, sum_eq_single_of_mem q hq, ite_eq_left hp]
  intro r hr hne
  exact ite_eq_right fun hs ↦ hrest r (mem_erase.mpr ⟨hne, (mem_sdiff.mp hr).1⟩)
    (mem_filter.mp hs).2.1

theorem pay_eq_W (hn : threshold ≤ N) (hp : p ∈ few N) : pay N p = Tables.W N (N - p) := by
  obtain ⟨hc, hcount⟩ := mem_filter.mp hp
  obtain ⟨hclean, hr, _⟩ := mem_filter.mp hc
  have hpool : p ∈ Sift.pool N := mem_filter.mpr
    ⟨(mem_sdiff.mp hclean).1, hr.1, (Exceptions.conditions hclean hr).2.2.1⟩
  rcases Nat.eq_zero_or_pos (smallCount N p) with hz | hz
  · have he : V20.low N (N - p) = [] := List.length_eq_zero_iff.mp hz
    exact (pay_whole ((F10.mem_base_iff hn).mpr ⟨hpool, he⟩)).trans (F06.W_nil hr he).symm
  have h1 : (V20.low N (N - p)).length = 1 := le_antisymm hcount hz
  obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp h1
  obtain ⟨q, hq, rfl⟩ := (F09.cell_iff hn hc (i := i)).mp (mem_filter.mpr ⟨hp, hi⟩)
  have he : (N - p).primeFactors ∩ latePrimes N = {q} := by
    refine Eq.trans ?_ hq
    ext r
    rw [mem_inter, mem_filter]
  have hl : q ∈ latePrimes N := (mem_inter.mp (he.symm ▸ mem_singleton_self q :
    q ∈ (N - p).primeFactors ∩ latePrimes N)).2
  have hs : p ∈ solo N q := by
    change p ∈ F11.fiber N (primes (highStart N)) q
    rw [← F11.prime_split (zero_lt_one.trans (above hn))]
    refine (F11.fiber_iff (fun _ h ↦ (mem_filter.mp (mem_sdiff.mp h).1).2)
      hl (mem_sdiff.mp hl).2).mpr ⟨?_, he⟩
    rw [← R55.survivors_eq hn]
    exact mem_filter.mpr ⟨hpool, hr⟩
  exact (pay_solo hl hs).trans (F06.W_single hr hi).symm

end Article169.G07
