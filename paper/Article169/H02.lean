import Article169.Weighted

/-! Exact transfer from the pooled logarithmic sum to the inclusive prime sum. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.H02
open Finset Real Weighted

variable {N q : ℕ}

/-- A common factor of the modulus and the residue would divide a pool prime. -/
theorem logAP_eq_zero (hq : ¬q.Coprime N) : logAP N q = 0 := by
  unfold logAP Sift.ap
  apply sum_eq_zero
  intro p hp
  apply ite_eq_right
  intro h
  obtain ⟨hm, _, hnd⟩ := mem_filter.mp hp
  have hpr := (mem_filter.mp hm).2
  have hd : N.gcd q ∣ p := by
    rw [← h.gcd_eq]
    exact Nat.gcd_dvd_left p q
  rcases (Nat.dvd_prime hpr).mp hd with h1 | he
  · exact hq (Nat.Coprime.symm h1)
  · exact hnd (he ▸ Nat.gcd_dvd_left N q)

/-- At the inclusive endpoint `N - 2` only prime divisors of `N` are missing. -/
theorem thetaAP_sub_logAP_eq (hn : 1 < N) (q : ℕ) :
    F20.thetaAP (x N) q N - logAP N q =
      ∑ p ∈ N.primeFactors with p ≤ N - 2 ∧ p ≡ N [MOD q], log p := by
  have hs : (Sift.pool N).filter (fun p ↦ p ≡ N [MOD q]) ⊆
      (Icc 1 (N - 2)).filter (fun p ↦ p ≡ N [MOD q] ∧ p.Prime) := by
    intro p hp
    obtain ⟨hm, hc⟩ := mem_filter.mp hp
    obtain ⟨hpr, hgap, _⟩ := mem_filter.mp hm
    have h := (mem_filter.mp hpr).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.one_le, by omega⟩, hc, h⟩
  rw [F20.thetaAP, x, Nat.floor_natCast, logAP, Sift.ap, ← sum_filter, ← sum_sdiff_eq_sub hs]
  refine sum_congr ?_ (fun _ _ ↦ rfl)
  ext p
  simp only [mem_sdiff, mem_filter, mem_Icc, Sift.pool, primes, mem_range, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨⟨_, hle⟩, hc, hp⟩, hout⟩
    have hd : p ∣ N := by
      by_contra hnd
      exact hout ⟨⟨⟨by omega, hp⟩, by omega, hnd⟩, hc⟩
    exact ⟨⟨hp, hd, by omega⟩, hle, hc⟩
  · rintro ⟨⟨hp, hd, _⟩, hle, hc⟩
    exact ⟨⟨⟨hp.one_le, hle⟩, hc, hp⟩, fun h ↦ h.1.2.2 hd⟩

/-- The missing logarithmic mass is bounded uniformly for every modulus. -/
theorem thetaAP_sub_logAP (hn : 1 < N) (q : ℕ) :
    0 ≤ F20.thetaAP (x N) q N - logAP N q ∧
      F20.thetaAP (x N) q N - logAP N q ≤ log N := by
  rw [thetaAP_sub_logAP_eq hn]
  have hp (p : ℕ) (h : p ∈ N.primeFactors) : 0 ≤ log p :=
    log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_le)
  refine ⟨sum_nonneg fun p h ↦ hp p (mem_filter.mp h).1, ?_⟩
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p h _ ↦ hp p h)).trans ?_
  have hne (p : ℕ) (h : p ∈ N.primeFactors) : (p : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero
  have hpos : 0 < ∏ p ∈ N.primeFactors, p :=
    prod_pos fun _ h ↦ (Nat.prime_of_mem_primeFactors h).pos
  rw [← log_prod hne, ← Nat.cast_prod]
  exact log_le_log (by exact_mod_cast hpos)
    (by exact_mod_cast Nat.le_of_dvd (by omega : 0 < N) (Nat.prod_primeFactors_dvd N))

end Article169.H02
