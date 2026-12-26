import Article169.Cut

/-! The ordinary sieve and the strict integer cutoff select the same pool primes. -/

namespace Article169.R55
open Finset Sift
open scoped Classical

variable {N : ℕ}

/-- The ceiling preserves the strict cutoff even at an integral power. -/
theorem small_eq (hn : threshold ≤ N) :
    small N ordinary = (primes (Cut.low N)).filter (fun q => ¬ q ∣ N) := by
  have h : (J02.bound N).primesLE = primes (Cut.low N) := by
    ext q
    rw [Nat.mem_primesLE, primes, mem_filter, mem_range, Cut.low, Cut.z,
      Nat.lt_ceil, J02.le_bound_iff hn]
  rw [J02.small_eq hn, h]

/-- Primes dividing N cannot divide the complement of a pool prime. -/
theorem survivors_eq (hn : threshold ≤ N) :
    V20.survivors N = K05.base N (Cut.low N) := by
  unfold V20.survivors K05.base
  refine filter_congr fun p hp => ?_
  have hr : Tables.rough N (N - p) ↔ ∀ q ∈ small N ordinary, ¬ q ∣ (N - p) :=
    root_iff hp ordinary
  rw [hr, small_eq hn]
  obtain ⟨hmem, _, hnd⟩ := mem_filter.mp hp
  obtain ⟨hlt, hpr⟩ := mem_filter.mp hmem
  constructor
  · intro h q hq hd
    refine h q (mem_filter.mpr ⟨hq, ?_⟩) hd
    intro hqN
    have heq := Q10.prime_eq_of_dvd_sub (mem_range.mp hlt).le hpr (mem_filter.mp hq).2 hqN hd
    exact hnd (heq.symm ▸ hqN)
  · exact fun h q hq => h q (mem_filter.mp hq).1

/-- Every live prime survives the ordinary sieve. -/
theorem live_subset (hn : threshold ≤ N) :
    Angle.live N ⊆ K05.base N (Cut.low N) := by
  rw [← survivors_eq hn]
  intro p hp
  obtain ⟨hc, hr, _⟩ := mem_filter.mp hp
  have hnd := (Exceptions.conditions hc hr).2.2.1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hr.1, hnd⟩, hr⟩

end Article169.R55
