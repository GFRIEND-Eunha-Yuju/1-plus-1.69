import Article169.Truncation

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.Q08
open Tables

theorem rough_iff_and {N m : ℕ} (h : m < N) :
    rough N m ↔ 1 < m ∧ ∀ p ∈ (primes N).filter
      (fun p : ℕ => Real.log p / Real.log N < 100 / 1149), ¬ p ∣ m := by
  unfold rough
  refine and_congr_right fun hm => ⟨?_, ?_⟩
  · intro hrough p hp hd
    obtain ⟨hpN, hlt⟩ := Finset.mem_filter.mp hp
    have hprime : p.Prime := (Finset.mem_filter.mp hpN).2
    exact (not_lt_of_ge (hrough p (hprime.mem_primeFactors hd (by omega)))) hlt
  · intro hfree p hp
    apply le_of_not_gt
    intro hlt
    have hpN : p ∈ primes N := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Nat.le_of_mem_primeFactors hp).trans_lt h),
        Nat.prime_of_mem_primeFactors hp⟩
    exact hfree p (Finset.mem_filter.mpr ⟨hpN, hlt⟩) (Nat.dvd_of_mem_primeFactors hp)

theorem rough_iff {N m : ℕ} (hm : 1 < m) (h : m < N) :
    rough N m ↔ ∀ p ∈ (primes N).filter
      (fun p : ℕ => Real.log p / Real.log N < 100 / 1149), ¬ p ∣ m :=
  (rough_iff_and h).trans (and_iff_right hm)

theorem rough_iff_and_coprime {N m : ℕ} (h : m < N) :
    rough N m ↔ 1 < m ∧ Nat.Coprime m
      (∏ p ∈ (primes N).filter (fun p : ℕ => Real.log p / Real.log N < 100 / 1149), p) := by
  rw [rough_iff_and h, Nat.coprime_prod_right_iff]
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp => ?_
  have hprime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  rw [Nat.coprime_comm, hprime.coprime_iff_not_dvd]

theorem rough_iff_coprime {N m : ℕ} (hm : 1 < m) (h : m < N) :
    rough N m ↔ Nat.Coprime m
      (∏ p ∈ (primes N).filter (fun p : ℕ => Real.log p / Real.log N < 100 / 1149), p) :=
  (rough_iff_and_coprime h).trans (and_iff_right hm)

end Article169.Q08
