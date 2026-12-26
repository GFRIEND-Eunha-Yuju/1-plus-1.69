import Article169.Selberg

/-! A finite Euler product bound for the Selberg denominator. -/

set_option autoImplicit false
namespace Article169.Z06
open Finset Y05 Y15

variable {N r D : ℕ} {S : Finset ℕ}

/-- Enlarging the family to all subsets of a prime set gives the full Euler product. -/
theorem G_mem_Ioc (he : Even N) (hD : 1 ≤ D) (hS : ∀ p ∈ S, Nat.Prime p)
    (hsub : family r D ⊆ S.powerset) :
    Selberg.G N r D ∈ Set.Ioc 0 (∏ p ∈ S, (1 - a N p)⁻¹) := by
  refine ⟨Selberg.G_pos he hD r, ?_⟩
  calc
    Selberg.G N r D ≤ ∑ t ∈ S.powerset, g (a N) t := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun t ht _ => ?_
      exact (g_pos fun p hp => a_mem_Ioo he (hS p (mem_powerset.mp ht hp))).le
    _ = _ := by
      unfold g
      rw [← prod_one_add]
      refine prod_congr rfl fun p hp => ?_
      have hpos := sub_pos.mpr (a_mem_Ioo he (hS p hp)).2
      field_simp
      ring

/-- For even N, the prime two contributes exactly two, independently of the row. -/
theorem G_le (he : Even N) (hD : 1 ≤ D) (hS : ∀ p ∈ S, Nat.Prime p ∧ 2 < p)
    (hcover : ∀ p : ℕ, p.Prime → 2 < p → p ≤ D → p ∈ S) (r : ℕ) :
    Selberg.G N r D ≤ 2 * ∏ p ∈ S, (1 - Y15.a N p)⁻¹ := by
  have hpr : ∀ p ∈ insert 2 S, Nat.Prime p := by
    intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact Nat.prime_two
    · exact (hS p h).1
  have hsub : family r D ⊆ (insert 2 S).powerset := by
    intro t ht
    refine mem_powerset.mpr fun p hp => ?_
    have hprime := all_prime ht hp
    rcases hprime.two_le.eq_or_lt with h | h
    · exact mem_insert.mpr (Or.inl h.symm)
    have hs := downward r D t ht {p} (singleton_subset_iff.mpr hp)
    have hle : p ≤ D := by simpa [Sift.modulus] using (mem_family.mp hs).2
    exact mem_insert_of_mem (hcover p hprime h hle)
  have h := (G_mem_Ioc he hD hpr hsub).2
  have h2 : 2 ∉ S := fun hp => (hS 2 hp).2.false
  have ha : a N 2 = 1 / 2 := by simp [a, even_iff_two_dvd.mp he]
  rw [prod_insert h2, ha, show ((1 : ℝ) - 1 / 2)⁻¹ = 2 by norm_num] at h
  exact h

end Article169.Z06
