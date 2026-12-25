import Article169.Truncation

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.Q14
open Tables

theorem rowSum_sift (N : ℕ) (r : Row) :
    rowSum N r = ∑ m ∈ (Finset.range N).filter (fun m => 1 < m ∧ (N - m).Prime),
      term N m r := by
  unfold rowSum
  trans ∑ p ∈ (primes N).filter (fun p => 1 < N - p), term N (N - p) r
  · symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hout
    have h : ¬ rough N (N - p) := fun hr => hout (Finset.mem_filter.mpr ⟨hp, hr.1⟩)
    exact ite_eq_right h
  · refine Finset.sum_nbij' (N - ·) (N - ·) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      simp only [primes, Finset.mem_filter, Finset.mem_range] at hp ⊢
      have hpos := hp.1.2.pos
      exact ⟨by omega, hp.2, by rw [Nat.sub_sub_self hp.1.1.le]; exact hp.1.2⟩
    · intro m hm
      simp only [primes, Finset.mem_filter, Finset.mem_range] at hm ⊢
      rw [Nat.sub_sub_self hm.1.le]
      exact ⟨⟨by omega, hm.2.2⟩, hm.2.1⟩
    · intro p hp
      simp only [primes, Finset.mem_filter, Finset.mem_range] at hp
      exact Nat.sub_sub_self hp.1.1.le
    · intro m hm
      exact Nat.sub_sub_self (Finset.mem_range.mp (Finset.mem_filter.mp hm).1).le

theorem even_eq_sub_two {N m : ℕ} (hN : Even N) (hm : Even m) (hp : (N - m).Prime) :
    m = N - 2 := by
  have hpos := hp.pos
  have hle : m ≤ N := by omega
  have htwo := hp.even_iff.mp ((Nat.even_sub hle).mpr (iff_of_true hN hm))
  omega

theorem rowSum_sift_even (N : ℕ) (r : Row) (hN : Even N) :
    rowSum N r = ∑ m ∈ (Finset.range N).filter
      (fun m => 1 < m ∧ (N - m).Prime ∧ (Odd m ∨ m = N - 2)), term N m r := by
  rw [rowSum_sift]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext m
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hlt, hm, hp⟩
    exact ⟨hlt, hm, hp, or_iff_not_imp_left.mpr fun h =>
      even_eq_sub_two hN (Nat.not_odd_iff_even.mp h) hp⟩
  · rintro ⟨hlt, hm, hp, _⟩
    exact ⟨hlt, hm, hp⟩

end Article169.Q14
