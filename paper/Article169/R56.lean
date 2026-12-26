import Article169.Cut

/-! The high sector survives the upper cutoff inside the sieve pool. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.R56
open Finset Real

variable {N : ℕ}

/-- Every prime factor of a high complement exceeds the real cutoff. -/
theorem dead_subset_base (hn : threshold ≤ N) :
    Cut.dead N ⊆ K05.base N (Cut.high N) := by
  intro p hp
  obtain ⟨hpool, r, s, hr, hs, hrs, heq, _, hlog⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hpool, ?_⟩
  intro q hq hd
  obtain ⟨hlt, hpr⟩ := mem_filter.mp hq
  rw [heq] at hd
  have hrq : r ≤ q := by
    rcases hpr.dvd_mul.mp hd with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hpr hr).mp h).symm.le
    · exact hrs.trans ((Nat.prime_dvd_prime_iff_eq hpr hs).mp h).symm.le
  have hlow := hlog.trans_le (log_le_log (by exact_mod_cast hr.pos)
    (show (r : ℝ) ≤ q by exact_mod_cast hrq))
  have hcut : (q : ℝ) < (N : ℝ) ^ (0.16 : ℝ) := Nat.lt_ceil.mp (mem_range.mp hlt)
  have hu := log_lt_log (by exact_mod_cast hpr.pos) hcut
  have hN : 0 < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  rw [log_rpow hN] at hu
  linarith only [hlow, hu, Sector.at_tower hn]

/-- Restricting the high sector to pool primes can only decrease its count. -/
theorem dead_card_le (N : ℕ) : (Cut.dead N).card ≤ Sector.highB N := by
  apply card_le_card
  intro p hp
  obtain ⟨hpool, hhigh⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨(mem_filter.mp hpool).1, hhigh⟩

/-- Only prime divisors of N can be lost on passing to the pool. -/
theorem highB_le_add_factors (hN : 4 ≤ N) :
    Sector.highB N ≤ (Cut.dead N).card + N.primeFactors.card := by
  have sub : (primes N).filter (fun p => Sector.high (N - p) N) ⊆
      Cut.dead N ∪ N.primeFactors := by
    intro p hp
    obtain ⟨hpr, hh⟩ := mem_filter.mp hp
    by_cases hd : p ∣ N
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨(mem_filter.mp hpr).2, hd, by omega⟩)
    · have hgt := (Q13.high_rough N (N - p) hN hh).1
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hpr, hgt, hd⟩, hh⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

/-- The missing primes fit within the endpoint allowance. -/
theorem highB_le (hn : threshold ≤ N) :
    (Sector.highB N : ℝ) ≤ ((Cut.dead N).card : ℝ) + H N / 10^100 := by
  have hc : (Sector.highB N : ℝ) ≤ ((Cut.dead N).card : ℝ) + N.primeFactors.card := by
    exact_mod_cast highB_le_add_factors (tower_facts.2.1.trans hn)
  exact hc.trans (add_le_add le_rfl
    ((le_mul_of_one_le_right (Nat.cast_nonneg _) (by norm_num)).trans (Q17.small hn)))

end Article169.R56
