import Article169.Thin

/-! Low marks count distinct prime divisors in the half-open late interval. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.F09
open Finset Real Tables Thin

variable {N m p r i : ℕ}

private theorem lt_cut_iff (hn : threshold ≤ N) {b : ℝ} (hb : 0 < b) :
    r < Cut.z N b ↔ log r / log N < b := by
  have hN : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N from above hn)
  have hpos := zero_lt_one.trans hN
  rw [Cut.z, Nat.lt_ceil]
  rcases r.eq_zero_or_pos with h | h
  · simp [h, rpow_pos_of_pos hpos b, hb]
  rw [div_lt_iff₀ (log_pos hN), ← log_rpow hpos,
    log_lt_log_iff (by exact_mod_cast h) (rpow_pos_of_pos hpos _)]

/-- Equality at the sixteenth edge belongs to the upper band. -/
theorem level_lt_iff (hn : threshold ≤ N) :
    level N r < 16 ↔ r < highStart N := by
  rw [highStart, lt_cut_iff hn (by norm_num : (0 : ℝ) < 0.2945)]
  refine ⟨fun h => lt_of_not_ge (fun he => h.not_ge (V20.level_ge he)), ?_⟩
  intro h
  by_contra! hl
  have he := Top.edge_le (by decide : 15 < 24) (show 15 < level N r from hl)
  change (((589 : ℚ) / 2000 : ℚ) : ℝ) ≤ _ at he
  norm_num at he
  linarith only [h, he]

/-- Roughness includes the ordinary lower endpoint, even at an integral power. -/
theorem low_le_of_rough (hn : threshold ≤ N) (hm : rough N m) (hr : r ∈ m.primeFactors) :
    Cut.low N ≤ r := by
  apply le_of_not_gt
  exact fun h => (hm.2 r hr).not_gt
    ((lt_cut_iff hn (show 0 < Sift.ordinary by norm_num [Sift.ordinary])).mp h)

theorem level_iff_late (hn : threshold ≤ N) (hm : rough N m) (hr : r ∈ m.primeFactors) :
    level N r < 16 ↔ r ∈ latePrimes N := by
  have hpr := Nat.prime_of_mem_primeFactors hr
  have hlo := low_le_of_rough hn hm hr
  simp only [level_lt_iff hn, latePrimes, mem_sdiff, primes, mem_filter, mem_range, hpr,
    and_true, not_lt, hlo]

/-- Deduplication precedes the level map, so equal labels retain their multiplicities. -/
theorem low_perm (hn : threshold ≤ N) (hm : rough N m) :
    (V20.low N m).Perm
      (((m.primeFactors.filter fun r => r ∈ latePrimes N).toList).map (level N)) := by
  have h := (List.perm_insertionSort (· ≤ ·)
    (m.primeFactorsList.dedup.map (level N))).filter (· < 16)
  rw [List.filter_map] at h
  refine h.trans (List.Perm.map _ ?_)
  apply (List.perm_ext_iff_of_nodup ((List.nodup_dedup _).filter _) (nodup_toList _)).mpr
  intro r
  simp only [List.mem_filter, List.mem_dedup, Function.comp_apply, decide_eq_true_eq,
    ← Nat.mem_primeFactors_iff_mem_primeFactorsList, mem_toList, mem_filter]
  exact and_congr_right fun hr => level_iff_late hn hm hr

/-- Each distinct late prime factor contributes exactly one low mark. -/
theorem smallCount_eq (hn : threshold ≤ N) (hp : p ∈ core N) :
    smallCount N p = ((N-p).primeFactors.filter fun r => r ∈ latePrimes N).card := by
  rw [smallCount, (low_perm hn (mem_filter.mp hp).2.1).length_eq, List.length_map, length_toList]

/-- The unique late prime determines the singleton label. -/
theorem cell_iff (hn : threshold ≤ N) (hp : p ∈ core N) :
    p ∈ cell N i ↔ ∃ r : ℕ,
      ((N-p).primeFactors.filter fun q => q ∈ latePrimes N) = {r} ∧ level N r = i := by
  have hperm := low_perm hn (mem_filter.mp hp).2.1
  constructor
  · intro hc
    have hl := (mem_filter.mp hc).2
    have hcard := (smallCount_eq hn hp).symm
    rw [smallCount, hl, List.length_singleton] at hcard
    obtain ⟨r, hr⟩ := card_eq_one.mp hcard
    rw [hl, hr, toList_singleton, List.map_singleton] at hperm
    exact ⟨r, hr, List.singleton_inj.mp hperm.symm.eq_singleton⟩
  · rintro ⟨r, hr, rfl⟩
    rw [hr, toList_singleton, List.map_singleton] at hperm
    have hl := hperm.eq_singleton
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp, by simp [smallCount, hl]⟩, hl⟩

/-- The empty cell consists of the core complements with no late prime factor. -/
theorem emptyCell_iff (hn : threshold ≤ N) (hp : p ∈ core N) :
    p ∈ emptyCell N ↔ ((N-p).primeFactors.filter fun r => r ∈ latePrimes N) = ∅ := by
  rw [← card_eq_zero, ← smallCount_eq hn hp]
  constructor
  · intro he
    exact List.length_eq_zero_iff.mpr (mem_filter.mp he).2
  · intro h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp, h.le.trans (Nat.zero_le _)⟩,
      List.length_eq_zero_iff.mp h⟩

end Article169.F09
