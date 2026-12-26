import Article169.Band

/-! Modulus bounds and divisibility for the two kinds of terms in the band form. -/

namespace Article169.G05
open Finset Real Sift Y15

variable {N D q m : ℕ} {s t : Finset ℕ}

private theorem mod_pos (hs : s ∈ family (Cut.low N) D) : 0 < modulus s :=
  Moment.mp fun _ hp => all_prime hs hp

/-- The two quadratic supports together cost at most twice the level exponent. -/
theorem unmarked_le (hn : threshold ≤ N) (hD : (D : ℝ) ≤ (N : ℝ) ^ (0.102 : ℝ))
    (hs : s ∈ family (Cut.low N) D) (ht : t ∈ family (Cut.low N) D) :
    (Nat.lcm (modulus s) (modulus t) : ℝ) ≤ (N : ℝ) ^ (0.204 : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  calc
    _ ≤ (D : ℝ) * D := by
      exact_mod_cast (Nat.lcm_le_mul (mod_pos hs) (mod_pos ht)).trans
        (Nat.mul_le_mul (mem_family.mp hs).2 (mem_family.mp ht).2)
    _ ≤ (N : ℝ) ^ (0.102 : ℝ) * (N : ℝ) ^ (0.102 : ℝ) :=
      mul_le_mul hD hD (by positivity) (by positivity)
    _ = _ := by rw [← rpow_add hN]; norm_num

/-- A mark lies strictly below the real cutoff, including when the cutoff is integral. -/
theorem marked_le (hn : threshold ≤ N) (hD : (D : ℝ) ≤ (N : ℝ) ^ (0.102 : ℝ))
    (hs : s ∈ family (Cut.low N) D) (ht : t ∈ family (Cut.low N) D)
    (hq : q ∈ primes (Thin.highStart N)) :
    (Nat.lcm q (Nat.lcm (modulus s) (modulus t)) : ℝ) ≤ (N : ℝ) ^ (0.4985 : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  obtain ⟨hlt, hp⟩ := mem_filter.mp hq
  have hq' : (q : ℝ) < (N : ℝ) ^ (0.2945 : ℝ) := by
    rw [← Nat.lt_ceil]
    exact mem_range.mp hlt
  calc
    _ ≤ (q : ℝ) * Nat.lcm (modulus s) (modulus t) := by
      exact_mod_cast Nat.lcm_le_mul hp.pos (Nat.lcm_pos (mod_pos hs) (mod_pos ht))
    _ ≤ (N : ℝ) ^ (0.2945 : ℝ) * (N : ℝ) ^ (0.204 : ℝ) :=
      mul_le_mul hq'.le (unmarked_le hn hD hs ht) (by positivity) (by positivity)
    _ = _ := by rw [← rpow_add hN]; norm_num

variable (hs : s ∈ family (Cut.low N) D) (ht : t ∈ family (Cut.low N) D)
include hs ht

private theorem union_prime : ∀ p ∈ s ∪ t, Nat.Prime p :=
  fun _ hp => (mem_union.mp hp).elim (all_prime hs) (all_prime ht)

/-- Shared primes need only one divisibility test. -/
theorem unmarked_dvd_iff :
    Nat.lcm (modulus s) (modulus t) ∣ m ↔ ∀ p ∈ s ∪ t, p ∣ m := by
  rw [Nat.lcm_dvd_iff, modulus, modulus,
    ← Q10.forall_dvd_iff_prod_dvd s m (fun _ hp => all_prime hs hp),
    ← Q10.forall_dvd_iff_prod_dvd t m (fun _ hp => all_prime ht hp)]
  simp only [mem_union, or_imp, forall_and]

theorem marked_dvd_iff :
    Nat.lcm q (Nat.lcm (modulus s) (modulus t)) ∣ m ↔ q ∣ m ∧ ∀ p ∈ s ∪ t, p ∣ m := by
  rw [Nat.lcm_dvd_iff, unmarked_dvd_iff hs ht]

theorem unmarked_eq : Nat.lcm (modulus s) (modulus t) = modulus (s ∪ t) := by
  have h (d : ℕ) : Nat.lcm (modulus s) (modulus t) ∣ d ↔ modulus (s ∪ t) ∣ d :=
    (unmarked_dvd_iff hs ht).trans (Q10.forall_dvd_iff_prod_dvd _ d (union_prime hs ht))
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

/-- Coprimality with N does not require disjoint supports. -/
theorem unmarked_coprime (hnd : ∀ p ∈ s ∪ t, ¬ p ∣ N) :
    N.Coprime (Nat.lcm (modulus s) (modulus t)) := by
  rw [unmarked_eq hs ht]
  exact Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((union_prime hs ht p hp).coprime_iff_not_dvd.mpr (hnd p hp)).symm

theorem marked_coprime (hq : q ∈ primes (Thin.highStart N)) (hqN : ¬ q ∣ N)
    (hnd : ∀ p ∈ s ∪ t, ¬ p ∣ N) :
    N.Coprime (Nat.lcm q (Nat.lcm (modulus s) (modulus t))) := by
  have hc := ((mem_filter.mp hq).2.coprime_iff_not_dvd.mpr hqN).symm
  exact (hc.mul_right (unmarked_coprime hs ht hnd)).of_dvd_right (Nat.lcm_dvd_mul _ _)

/-- A fresh prime is coprime to the entire unmarked modulus. -/
theorem mark_coprime (hq : q ∈ primes (Thin.highStart N)) (hf : q ∉ s ∪ t) :
    q.Coprime (Nat.lcm (modulus s) (modulus t)) := by
  rw [unmarked_eq hs ht]
  exact Nat.coprime_prod_right_iff.mpr fun p hp =>
    (Nat.coprime_primes (mem_filter.mp hq).2 (union_prime hs ht p hp)).mpr
      (fun e => hf (e.symm ▸ hp))

theorem marked_eq_mul (hq : q ∈ primes (Thin.highStart N)) (hf : q ∉ s ∪ t) :
    Nat.lcm q (Nat.lcm (modulus s) (modulus t)) = q * modulus (s ∪ t) := by
  rw [(mark_coprime hs ht hq hf).lcm_eq_mul, unmarked_eq hs ht]

/-- A late mark is automatically absent from both low supports. -/
theorem late_eq_mul (hq : q ∈ Thin.latePrimes N) :
    Nat.lcm q (Nat.lcm (modulus s) (modulus t)) = q * modulus (s ∪ t) := by
  obtain ⟨hp, hn⟩ := mem_sdiff.mp hq
  exact marked_eq_mul hs ht hp (fun h => hn (union_subset (allowed hs) (allowed ht) h))

end Article169.G05
