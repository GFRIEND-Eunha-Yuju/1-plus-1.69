import Article169.Band
import Article169.F11

/-! Exact unit-weight progression sums for the high cutoff and isolated late hits. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.G11
open Finset Sift Thin Band F11

variable {N q : ℕ}

/-- The high sieve omits primes dividing N, which cannot hit a pool complement. -/
def sievePrimes (N : ℕ) := eligible N (primes (highStart N))

theorem whole_card (N : ℕ) :
    ((Band.whole N).card : ℝ) = sumAP N (sievePrimes N) (fun _ => 1) :=
  (K05.sumAP_eq_base N (highStart N)).symm

theorem solo_card (N q : ℕ) :
    ((Band.solo N q).card : ℝ) =
      siftedAP N q ((sievePrimes N).erase q) (fun _ => 1) := by
  simpa only [Band.solo, F11.fiber, sievePrimes, sum_const, nsmul_eq_mul, mul_one] using
    F11.fiber_sum (s := primes (highStart N)) N q (fun _ => 1)
      (fun _ hr => (mem_filter.mp hr).2)

theorem solo_empty_of_dvd (hq : q.Prime) (hd : q ∣ N) : Band.solo N q = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  obtain ⟨h, hq', _⟩ := mem_filter.mp hp
  exact F11.not_dvd_of_hit h hq hq' hd

/-- The marked prime occurs once in the modulus, independently of its valuation. -/
theorem solo_card_ap (N : ℕ) (hq : q.Prime) :
    ((Band.solo N q).card : ℝ) =
      ∑ t ∈ ((sievePrimes N).erase q).powerset,
        (-1 : ℝ) ^ t.card * ap N (fun _ => 1) (q * modulus t) := by
  rw [solo_card]
  exact siftedAP_expansion N _ hq
    (fun _ h => (mem_filter.mp (mem_filter.mp (mem_erase.mp h).2).1).2) (notMem_erase _ _)

private theorem late_prime (hq : q ∈ latePrimes N) : q.Prime :=
  (mem_filter.mp (mem_sdiff.mp hq).1).2

/-- Remove the empty progressions before expanding the marked part of the score. -/
theorem solo_sum (N : ℕ) :
    (∑ q ∈ latePrimes N, Band.value N q * ((Band.solo N q).card : ℝ)) =
      ∑ q ∈ eligible N (latePrimes N),
        Band.value N q * siftedAP N q ((sievePrimes N).erase q) (fun _ => 1) := by
  calc
    _ = ∑ q ∈ eligible N (latePrimes N), Band.value N q * ((Band.solo N q).card : ℝ) := by
      symm
      refine sum_subset (filter_subset _ _) fun q hq hout => ?_
      have hd : q ∣ N := by_contra fun h => hout (mem_filter.mpr ⟨hq, h⟩)
      simp [solo_empty_of_dvd (late_prime hq) hd]
    _ = _ := sum_congr rfl fun q _ => by rw [solo_card]

theorem solo_sum_ap (N : ℕ) :
    (∑ q ∈ latePrimes N, Band.value N q * ((Band.solo N q).card : ℝ)) =
      ∑ q ∈ eligible N (latePrimes N), Band.value N q *
        ∑ t ∈ ((sievePrimes N).erase q).powerset,
          (-1 : ℝ) ^ t.card * ap N (fun _ => 1) (q * modulus t) := by
  rw [solo_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [← solo_card, solo_card_ap N (late_prime (mem_filter.mp hq).1)]

/-- Restoring the high-sector deduction leaves one full sieve and the marked sieves. -/
theorem raw_add_dead (N : ℕ) :
    Band.raw N + 18 * ((Cut.dead N).card : ℝ) =
      18 * sumAP N (sievePrimes N) (fun _ => 1) +
      ∑ q ∈ eligible N (latePrimes N),
        Band.value N q * siftedAP N q ((sievePrimes N).erase q) (fun _ => 1) := by
  rw [Band.raw, sub_add_cancel, whole_card, solo_sum]

theorem raw_add_dead_ap (N : ℕ) :
    Band.raw N + 18 * ((Cut.dead N).card : ℝ) =
      18 * (∑ t ∈ (sievePrimes N).powerset,
        (-1 : ℝ) ^ t.card * ap N (fun _ => 1) (modulus t)) +
      ∑ q ∈ eligible N (latePrimes N), Band.value N q *
        ∑ t ∈ ((sievePrimes N).erase q).powerset,
          (-1 : ℝ) ^ t.card * ap N (fun _ => 1) (q * modulus t) := by
  rw [Band.raw, sub_add_cancel, whole_card, sumAP, solo_sum_ap]

/-- Inserting the marked prime reverses the sign in the full divisor sum. -/
theorem solo_reindex (hq : q ∈ latePrimes N) :
    ((Band.solo N q).card : ℝ) = ∑ t ∈ (sievePrimes N).powerset,
      if q ∈ t then -((-1 : ℝ) ^ t.card * ap N (fun _ => 1) (modulus t)) else 0 := by
  by_cases hd : q ∣ N
  · rw [solo_empty_of_dvd (late_prime hq) hd, card_empty, Nat.cast_zero]
    symm
    refine sum_eq_zero fun t ht => ite_eq_right fun h => ?_
    exact (mem_filter.mp (mem_powerset.mp ht h)).2 hd
  have hs : q ∈ sievePrimes N := mem_filter.mpr ⟨(mem_sdiff.mp hq).1, hd⟩
  rw [solo_card_ap N (late_prime hq)]
  conv_rhs =>
    rw [← insert_erase hs, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hne : q ∉ t := notMem_mono (mem_powerset.mp ht) (notMem_erase _ _)
  have hm : modulus (insert q t) = q * modulus t := prod_insert hne
  simp [hne, hm, card_insert_of_notMem hne, pow_succ]

/-- A single squarefree divisor sum collects all the marked contributions. -/
theorem raw_add_dead_collected (N : ℕ) :
    Band.raw N + 18 * ((Cut.dead N).card : ℝ) =
      ∑ t ∈ (sievePrimes N).powerset, (-1 : ℝ) ^ t.card *
        (18 - ∑ q ∈ latePrimes N with q ∈ t, Band.value N q) *
        ap N (fun _ => 1) (modulus t) := by
  let g := fun t : Finset ℕ => (-1 : ℝ) ^ t.card * ap N (fun _ => 1) (modulus t)
  have he (q : ℕ) (hq : q ∈ latePrimes N) :
      Band.value N q * ((Band.solo N q).card : ℝ) =
        ∑ t ∈ (sievePrimes N).powerset, (if q ∈ t then Band.value N q else 0) * (-g t) := by
    rw [solo_reindex hq, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    by_cases h : q ∈ t <;> simp [h, g]
  rw [Band.raw, sub_add_cancel, whole_card, sumAP, sum_congr rfl he, sum_comm, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_mul, ← sum_filter]
  unfold g
  ring

end Article169.G11
