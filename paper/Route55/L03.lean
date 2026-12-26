import Route53.Scheme53
import Route52.J12a

/-! Singleton moduli in the signed scheme and their reciprocal totient mass. -/

set_option autoImplicit false
namespace Article169.BL03
open Finset Sift Tables Core53 Scheme53 Real

variable {N q : ℕ}

private theorem cutoff (hn : threshold ≤ N) (hq : q.Prime) :
    Cut.low N ≤ q ↔ ordinary ≤ V04.size N q := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  rw [Cut.low, Cut.z, Nat.ceil_le, V04.size, le_div_iff₀ (log_pos hN),
    ← log_rpow hp, log_le_log_iff (rpow_pos_of_pos hp _) (by exact_mod_cast hq.pos)]

/-- The band already excludes the prime divisors of the target. -/
theorem singleton_mem (hn : threshold ≤ N) {i : ℕ} (hi : i < 16) :
    {q} ∈ eligible N [i] ↔ q ∈ J12a.band N i := by
  have htag : labels (tag N [i]) {q} = [level N q] := by
    simp [labels, tag, show ¬ 100 ≤ i by omega]
  constructor
  · intro ht
    obtain ⟨ht,hc⟩ := mem_filter.mp ht
    obtain ⟨ht,hs⟩ := mem_filter.mp ht
    obtain ⟨hm,hl⟩ := mem_filter.mp (S06.subset_low ht (mem_singleton_self q))
    have hp := (mem_filter.mp hm).2
    have he : level N q = i := List.singleton_inj.mp (htag.symm.trans (mem_filter.mp ht).2)
    have hlow := (cutoff hn hp).mpr (hs q (mem_singleton_self q))
    have hc' : N.Coprime q := by simpa only [modulus, prod_singleton] using hc
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨F18.mem_late.mpr ⟨hp,hlow,(F18.low_iff (above hn) hp).mp hl⟩,
        hp.coprime_iff_not_dvd.mp hc'.symm⟩,he⟩
  · intro hq
    obtain ⟨hm,he⟩ := mem_filter.mp hq
    obtain ⟨hlate,hd⟩ := mem_filter.mp hm
    obtain ⟨hp,hlo,hhi⟩ := F18.mem_late.mp hlate
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have hu : Thin.highStart N ≤ N :=
      Nat.ceil_le.mpr (rpow_le_self_of_one_le hN (by norm_num : (0.2945 : ℝ) ≤ 1))
    have hpr : q ∈ primes N := mem_filter.mpr ⟨mem_range.mpr (hhi.trans_le hu),hp⟩
    have ht : {q} ∈ choices N [i] := mem_filter.mpr
      ⟨mem_powerset.mpr (singleton_subset_iff.mpr (mem_filter.mpr ⟨hpr,he.trans_lt hi⟩)),
        htag.trans (congrArg (fun j => [j]) he)⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨ht, ?_⟩, ?_⟩
    · intro a ha
      rw [mem_singleton.mp ha]
      exact (cutoff hn hp).mp hlo
    · rw [modulus, prod_singleton]
      exact (hp.coprime_iff_not_dvd.mpr hd).symm

/-- Every eligible choice for a low singleton key consists of one band prime. -/
theorem singleton (hn : threshold ≤ N) {i : ℕ} (hi : i < 16) :
    Scheme53.eligible N [i] = (J12a.band N i).image (fun p => {p}) := by
  ext t
  constructor
  · intro ht
    have hc : t.card = 1 := S06.card_choices (mem_filter.mp (mem_filter.mp ht).1).1
    obtain ⟨q,rfl⟩ := card_eq_one.mp hc
    exact mem_image.mpr ⟨q, (singleton_mem hn hi).mp ht, rfl⟩
  · intro ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    exact (singleton_mem hn hi).mpr hq

/-- The reciprocal totient normalization has no multiplicity factor. -/
theorem reciprocal (hn : threshold ≤ N) {i : ℕ} (hi : i < 16) :
    (∑ t ∈ Scheme53.eligible N [i], 1 / ((modulus t).totient : ℝ)) =
      ∑ q ∈ J12a.band N i, 1 / ((q : ℝ) - 1) := by
  rw [singleton hn hi, sum_image]
  · refine sum_congr rfl fun q hq => ?_
    have hp := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
    rw [modulus, prod_singleton, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  · exact fun _ _ _ _ he => Finset.singleton_inj.mp he

end Article169.BL03
