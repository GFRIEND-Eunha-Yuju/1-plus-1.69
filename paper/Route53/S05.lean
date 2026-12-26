import Route53.Core53

/-! Count the matching low prime subsets by their squarefree moduli. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.S05
open Core53 Finset Sift Tables

/-- On the pool, divisibility selects exactly the matching subsets of the
low prime factors of the complement. This holds even before sifting. -/
theorem choices_filter {N p : ℕ} (hp : p ∈ pool N) (k : List ℕ) :
    ((choices N k).filter fun t => modulus t ∣ N - p) =
      (low N (N - p).primeFactors).powerset.filter fun t => labels (tag N k) t = k := by
  have hp' := (mem_filter.mp (mem_filter.mp hp).1).2.pos
  have hm := (mem_filter.mp hp).2.1
  have hlt : N - p < N := by omega
  ext t
  simp only [choices, mem_filter, mem_powerset]
  constructor
  · rintro ⟨⟨ht, hk⟩, hd⟩
    have hpr : ∀ q ∈ t, q.Prime :=
      fun q hq => (mem_filter.mp (mem_filter.mp (ht hq)).1).2
    have hdvd := (Q10.forall_dvd_iff_prod_dvd t (N - p) hpr).mpr hd
    refine ⟨fun q hq => mem_filter.mpr ⟨?_, (mem_filter.mp (ht hq)).2⟩, hk⟩
    exact Nat.mem_primeFactors.mpr ⟨hpr q hq, hdvd q hq, by omega⟩
  · rintro ⟨ht, hk⟩
    have hf (q : ℕ) (hq : q ∈ t) := Nat.mem_primeFactors.mp (mem_filter.mp (ht hq)).1
    refine ⟨⟨fun q hq => mem_filter.mpr ⟨?_, (mem_filter.mp (ht hq)).2⟩, hk⟩, ?_⟩
    · have hle := Nat.le_of_dvd (show 0 < N - p by omega) (hf q hq).2.1
      exact mem_filter.mpr ⟨mem_range.mpr (hle.trans_lt hlt), (hf q hq).1⟩
    · exact (Q10.forall_dvd_iff_prod_dvd t (N - p) (fun q hq => (hf q hq).1)).mp
        fun q hq => (hf q hq).2.1

/-- Interchange the pool and the matching subsets after expanding the ordinary sieve. -/
theorem tally_eq (N : ℕ) (k : List ℕ) : tally N k = obsSum N k := by
  unfold tally obsSum
  simp only [← V04.sift_mark, expand _ _ _ (is_prime N ordinary)]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have hr : rough N (N - p) ↔ ∀ q ∈ small N ordinary, ¬ q ∣ N - p :=
    root_iff hp ordinary
  rw [← mul_sum]
  simp only [indicator, ← hr, ite_mul, one_mul, zero_mul]
  rw [expected, matchCount, ← choices_filter hp k]
  simp only [V04.mark, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

end Article169.S05
