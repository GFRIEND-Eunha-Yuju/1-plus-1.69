import Article169.Joint

/-! Exact finite products for the pooled sieve density. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.U01
open Sift

/-- All odd primes below the sieve cutoff, including divisors of N. -/
def oddSieve (N : ℕ) (c : ℝ) : Finset ℕ :=
  (primes N).filter fun p => 2 < p ∧ Real.log p / Real.log N < c

theorem small_eq_filter {N : ℕ} (he : Even N) (c : ℝ) :
    small N c = (oddSieve N c).filter (fun p => ¬ p ∣ N) := by
  ext p
  simp only [small, oddSieve, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hc, hd⟩
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    have hne : 2 ≠ p := fun h => hd (h ▸ even_iff_two_dvd.mp he)
    exact ⟨⟨hp, lt_of_le_of_ne hprime.two_le hne, hc⟩, hd⟩
  · rintro ⟨⟨hp, _, hc⟩, hd⟩
    exact ⟨hp, hc, hd⟩

/-- The correction cancels exactly the local factors at primes dividing N. -/
theorem density_small {N : ℕ} (he : Even N) (c : ℝ) :
    Q11.density (small N c) =
      (∏ p ∈ oddSieve N c, ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
      ∏ p ∈ (oddSieve N c).filter (fun p => p ∣ N), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  rw [Q11.density, small_eq_filter he c, Finset.prod_filter, Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.1
  have h : (2 : ℝ) < p := by exact_mod_cast hp2
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  by_cases hd : p ∣ N
  · have h2 := (sub_pos.mpr h).ne'
    rw [ite_eq_right (not_not.mpr hd), ite_eq_left hd, div_mul_div_comm,
      mul_comm ((p : ℝ) - 2), div_self (mul_ne_zero h1 h2)]
  · rw [ite_eq_left hd, ite_eq_right hd, mul_one, eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]
    ring

/-- The pooled criterion with both finite products explicit. -/
theorem pooled_iff {N : ℕ} (he : Even N) (er M : ℝ) :
    Joint.Pooled N er ↔ (R - 18 * er) * H N ≤
      M * ((∏ p ∈ oddSieve N ordinary, ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
        ∏ p ∈ (oddSieve N ordinary).filter (fun p => p ∣ N),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) +
      remainder N (small N ordinary) (Joint.combined N) M := by
  rw [Joint.pooled_iff N er M, density_small he]

end Article169.U01
