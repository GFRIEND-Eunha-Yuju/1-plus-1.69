import Article169.Thin

/-! Two low marks on a clean complement exclude primes and semiprimes. -/

namespace Article169.F05
open Finset Real Tables
open scoped Classical

variable {N m p : ℕ}

/-- Sorting preserves the low count, and removing repeated primes can only reduce it. -/
private theorem low_le (N m : ℕ) :
    (V20.low N m).length ≤ (m.primeFactorsList.filter fun q => level N q < 16).length := by
  have h := (List.perm_insertionSort (· ≤ ·) (m.primeFactorsList.dedup.map (level N))).filter
    (· < 16)
  rw [V20.low, marks, h.length_eq, List.filter_map, List.length_map]
  exact ((List.dedup_sublist _).filter _).length_le

/-- With two low marks, even the larger prime of a semiprime lies below N^0.2945. -/
theorem two_lt_cut (hn : threshold ≤ N) (ht : Two m) (hl : 2 ≤ (V20.low N m).length) :
    m < Cut.z N 0.589 := by
  have hc := hl.trans (low_le N m)
  rcases ht with h | ⟨r, q, hr, hq, hrq, rfl⟩
  · have hlen := hc.trans (List.length_filter_le _ _)
    simp [Nat.primeFactorsList_prime h] at hlen
  have hf := Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero
  rw [Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hq] at hf
  rw [(hf.filter (fun p => level N p < 16)).length_eq] at hc
  have hlow : level N q < 16 := by
    by_contra hhigh
    by_cases hsmall : level N r < 16 <;> simp [hhigh, hsmall] at hc
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hN0 := zero_lt_one.trans hN
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hqlog : log q / log N < 0.2945 := lt_of_not_ge (fun h => hlow.not_ge (V20.level_ge h))
  rw [Cut.z, Nat.lt_ceil, Nat.cast_mul,
    ← log_lt_log_iff (mul_pos hr0 hq0) (rpow_pos_of_pos hN0 _),
    log_mul hr0.ne' hq0.ne', log_rpow hN0]
  linarith only [(div_lt_iff₀ (log_pos hN)).mp hqlog,
    log_le_log hr0 (Nat.cast_le.mpr hrq)]

/-- The clean lower cutoff exceeds the product of two low prime factors. -/
theorem pow_lt_tiny (hn : threshold ≤ N) :
    (N : ℝ) ^ (0.589 : ℝ) < Sector.tiny N := by
  have hl := Sector.at_tower hn
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hd : 0 < 1 + log N := by linarith only [hl]
  unfold Sector.tiny
  rw [← log_lt_log_iff (rpow_pos_of_pos hN _) (div_pos hN (pow_pos hd 12)),
    log_rpow hN, log_div hN.ne' (pow_pos hd 12).ne', log_pow, Nat.cast_ofNat]
  linarith only [Sector.log_cut hl, hl]

/-- A clean rough complement with at least two low marks belongs to the live set. -/
theorem many_live (hn : threshold ≤ N) (hp : p ∈ Thin.many N) : p ∈ Angle.live N := by
  obtain ⟨hcore, hl⟩ := mem_filter.mp hp
  obtain ⟨hc, hr, _⟩ := mem_filter.mp hcore
  refine mem_filter.mpr ⟨hc, hr, fun ht => ?_⟩
  have hcut := two_lt_cut hn ht hl
  rw [Cut.z, Nat.lt_ceil] at hcut
  exact (Exceptions.conditions hc hr).2.2.2.1.not_ge (hcut.trans (pow_lt_tiny hn)).le

theorem many_subset_live (hn : threshold ≤ N) : Thin.many N ⊆ Angle.live N :=
  fun _ hp => many_live hn hp

end Article169.F05
