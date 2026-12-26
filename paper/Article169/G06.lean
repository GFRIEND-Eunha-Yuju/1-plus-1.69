import Article169.Band
import Article169.F06
import Article169.F09
import Article169.F10

/-! The empty and singleton bands on the entire sieve pool. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.G06
open Finset Tables Thin Band

variable {N p q i : ℕ}

/-- No prime below the upper cutoff divides the complement. -/
theorem whole_iff (hn : threshold ≤ N) (hp : p ∈ Sift.pool N) :
    p ∈ whole N ↔ rough N (N - p) ∧ V20.low N (N - p) = [] := by
  rw [whole, F10.mem_base_iff hn]
  refine ⟨fun h => ⟨⟨(mem_filter.mp hp).2.1, ?_⟩, h.2⟩, fun h => ⟨hp, h.2⟩⟩
  intro r hr
  have hle := (F10.low_nil_iff hn).mp h.2 r hr
  exact le_trans (by norm_num : (100 : ℝ) / 1149 ≤ 0.2945)
    ((F10.highStart_le_iff hn (Nat.prime_of_mem_primeFactors hr)).mp hle)

/-- A singleton specifies the prime itself, even when several primes have the same level. -/
theorem solo_iff_points (hp : p ∈ Sift.pool N) (hq : q ∈ latePrimes N) :
    p ∈ solo N q ↔ points N p = {q} := by
  constructor
  · intro h
    obtain ⟨_, hd, he⟩ := mem_filter.mp h
    ext r
    rw [points, mem_filter, mem_singleton]
    exact ⟨fun h => by_contra fun ne => he r (mem_erase.mpr ⟨ne, h.1⟩) h.2,
      fun e => e.symm ▸ ⟨(mem_sdiff.mp hq).1, hd⟩⟩
  · intro h
    have hm : q ∈ points N p := h.symm ▸ mem_singleton_self q
    refine mem_filter.mpr ⟨hp, (mem_filter.mp hm).2, fun r hr hd => ?_⟩
    have hr' : r ∈ points N p := mem_filter.mpr ⟨(mem_erase.mp hr).2, hd⟩
    rw [h, mem_singleton] at hr'
    exact (mem_erase.mp hr).1 hr'

/-- On rough complements the points are exactly the distinct late prime divisors. -/
theorem low_perm_points (hn : threshold ≤ N) (hr : rough N (N - p)) :
    (V20.low N (N - p)).Perm ((points N p).toList.map (level N)) := by
  have he : points N p = (N - p).primeFactors.filter (fun r => r ∈ latePrimes N) := by
    ext r
    rw [points, mem_filter, mem_filter]
    constructor
    · rintro ⟨hm, hd⟩
      have hf : r ∈ (N - p).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hm).2, hd, (zero_lt_one.trans hr.1).ne'⟩
      exact ⟨hf, mem_sdiff.mpr ⟨hm, fun h =>
        (mem_range.mp (mem_filter.mp h).1).not_ge (F09.low_le_of_rough hn hr hf)⟩⟩
    · exact fun h => ⟨(mem_sdiff.mp h.2).1, Nat.dvd_of_mem_primeFactors h.1⟩
  rw [he]
  exact F09.low_perm hn hr

/-- The only allowed divisor below the upper cutoff is already above the lower cutoff. -/
theorem solo_low (hn : threshold ≤ N) (hq : q ∈ latePrimes N) (hs : p ∈ solo N q) :
    rough N (N - p) ∧ V20.low N (N - p) = [level N q] := by
  obtain ⟨hp, _, hex⟩ := mem_filter.mp hs
  obtain ⟨hhi, hlo⟩ := mem_sdiff.mp hq
  obtain ⟨hlt, hpr⟩ := mem_filter.mp hhi
  have hz : Cut.low N ≤ q := le_of_not_gt fun h => hlo (mem_filter.mpr ⟨mem_range.mpr h, hpr⟩)
  have hb : p ∈ K05.base N (Cut.low N) := by
    refine mem_filter.mpr ⟨hp, fun r hr => hex r (mem_erase.mpr ?_)⟩
    obtain ⟨hl, hrp⟩ := mem_filter.mp hr
    have h := (mem_range.mp hl).trans_le hz
    exact ⟨h.ne, mem_filter.mpr ⟨mem_range.mpr (h.trans (mem_range.mp hlt)), hrp⟩⟩
  rw [← R55.survivors_eq hn] at hb
  have hr := (mem_filter.mp hb).2
  have h := low_perm_points hn hr
  rw [(solo_iff_points hp hq).mp hs, toList_singleton, List.map_singleton] at h
  exact ⟨hr, h.eq_singleton⟩

/-- The label of a singleton comes from its unique late prime divisor. -/
theorem singleton_iff (hn : threshold ≤ N) (hp : p ∈ Sift.pool N) :
    rough N (N - p) ∧ V20.low N (N - p) = [i] ↔
      ∃ q ∈ latePrimes N, p ∈ solo N q ∧ level N q = i := by
  constructor
  · rintro ⟨hr, hi⟩
    have h := low_perm_points hn hr
    rw [hi] at h
    have hc : (points N p).card = 1 := by
      simpa only [List.length_map, length_toList, List.length_singleton] using h.length_eq.symm
    obtain ⟨q, he⟩ := card_eq_one.mp hc
    have hm : q ∈ points N p := he.symm ▸ mem_singleton_self q
    obtain ⟨hpr, hd⟩ := mem_filter.mp hm
    have hf : q ∈ (N - p).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hpr).2, hd, (zero_lt_one.trans hr.1).ne'⟩
    have hq := (F09.level_iff_late hn hr hf).mp
      ((F09.level_lt_iff hn).mpr (mem_range.mp (mem_filter.mp hpr).1))
    rw [he, toList_singleton, List.map_singleton] at h
    exact ⟨q, hq, (solo_iff_points hp hq).mpr he, List.singleton_inj.mp h.symm.eq_singleton⟩
  · rintro ⟨q, hq, hs, rfl⟩
    exact solo_low hn hq hs

/-- The classification needs only pool membership, with no cleanliness condition. -/
theorem classify (hn : threshold ≤ N) (hp : p ∈ Sift.pool N) :
    (p ∈ whole N ∨ ∃ q ∈ latePrimes N, p ∈ solo N q) ↔
      rough N (N - p) ∧ smallCount N p ≤ 1 := by
  constructor
  · rintro (hw | ⟨q, hq, hs⟩)
    · obtain ⟨hr, h⟩ := (whole_iff hn hp).mp hw
      exact ⟨hr, by simp [smallCount, h]⟩
    · obtain ⟨hr, h⟩ := solo_low hn hq hs
      exact ⟨hr, by simp [smallCount, h]⟩
  · rintro ⟨hr, hc⟩
    match h : V20.low N (N - p) with
    | [] => exact Or.inl ((whole_iff hn hp).mpr ⟨hr, h⟩)
    | [i] =>
      obtain ⟨q, hq, hs, _⟩ := (singleton_iff hn hp).mp ⟨hr, h⟩
      exact Or.inr ⟨q, hq, hs⟩
    | _ :: _ :: _ => simp [smallCount, h] at hc

theorem W_whole (hn : threshold ≤ N) (hw : p ∈ whole N) : W N (N - p) = 18 := by
  obtain ⟨hr, h⟩ := (whole_iff hn (mem_filter.mp hw).1).mp hw
  exact F06.W_nil hr h

theorem W_solo (hn : threshold ≤ N) (hq : q ∈ latePrimes N) (hs : p ∈ solo N q) :
    W N (N - p) = value N q := by
  obtain ⟨hr, h⟩ := solo_low hn hq hs
  exact F06.W_single hr h

/-- Two occupied singleton bands at the same pool prime have the same divisor. -/
theorem solo_unique {r : ℕ} (hq : q ∈ latePrimes N) (hr : r ∈ latePrimes N)
    (hs : p ∈ solo N q) (ht : p ∈ solo N r) : q = r := by
  have hp := (mem_filter.mp hs).1
  exact Finset.singleton_inj.mp
    (((solo_iff_points hp hq).mp hs).symm.trans ((solo_iff_points hp hr).mp ht))

/-- The band payment counts each qualifying pool prime exactly once. -/
theorem pay_eq (hn : threshold ≤ N) (hp : p ∈ Sift.pool N) :
    pay N p = if rough N (N - p) ∧ smallCount N p ≤ 1 then W N (N - p) else 0 := by
  unfold pay
  by_cases hw : p ∈ whole N
  · have h := (classify hn hp).mp (Or.inl hw)
    rw [ite_eq_left hw, ite_eq_left h, W_whole hn hw, sum_eq_zero, add_zero]
    intro q hq
    refine ite_eq_right fun hs => ?_
    have he := ((whole_iff hn hp).mp hw).2.symm.trans (solo_low hn hq hs).2
    cases he
  rw [ite_eq_right hw, zero_add]
  by_cases hex : ∃ q ∈ latePrimes N, p ∈ solo N q
  · have h := (classify hn hp).mp (Or.inr hex)
    obtain ⟨q, hq, hs⟩ := hex
    rw [ite_eq_left h, W_solo hn hq hs, sum_eq_single_of_mem q hq, ite_eq_left hs]
    exact fun r hr hne => ite_eq_right fun ht => hne (solo_unique hr hq ht hs)
  · rw [ite_eq_right (mt (classify hn hp).mpr (not_or.mpr ⟨hw, hex⟩))]
    exact sum_eq_zero fun q hq => ite_eq_right fun hs => hex ⟨q, hq, hs⟩

end Article169.G06
