import Article169.Truncation

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.Q11

def density (s : Finset ℕ) : ℝ :=
  ∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))

private theorem cast_totient_prod (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (Nat.totient (∏ p ∈ s, p) : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hprime := hs p (Finset.mem_insert_self p s)
    have hrest : ∀ q ∈ s, Nat.Prime q := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hprime (hrest q hq)).mpr (fun h ↦ hp (h.symm ▸ hq))
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hcop,
      Nat.cast_mul, Nat.totient_prime hprime, Nat.cast_sub hprime.one_le, Nat.cast_one, ih hrest]

theorem density_eq_sum (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    density s = ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card / (Nat.totient (∏ p ∈ t, p) : ℝ) := by
  unfold density
  simp only [sub_eq_add_neg, ← neg_div]
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl ?_
  intro t ht
  have htprime : ∀ p ∈ t, Nat.Prime p := fun p hp ↦ hs p (Finset.mem_powerset.mp ht hp)
  rw [Finset.prod_div_distrib, Finset.prod_const, cast_totient_prod t htprime]
  simp only [sub_eq_add_neg]

theorem density_eq_zero_of_two_mem {s : Finset ℕ} (h2 : 2 ∈ s) : density s = 0 := by
  exact Finset.prod_eq_zero h2 (by norm_num)

theorem density_pos (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (h2 : 2 ∉ s) :
    0 < density s := by
  apply Finset.prod_pos
  intro p hp
  have hgt : (2 : ℝ) < p := by
    exact_mod_cast lt_of_le_of_ne (hs p hp).two_le (fun he ↦ h2 (he.symm ▸ hp))
  have hden : (1 : ℝ) < (p : ℝ) - 1 := by linarith
  exact sub_pos.mpr (by simpa using one_div_lt_one_div_of_lt zero_lt_one hden)

theorem density_nonneg (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) : 0 ≤ density s := by
  by_cases h2 : 2 ∈ s
  · exact (density_eq_zero_of_two_mem h2).ge
  · exact (density_pos s hs h2).le

theorem density_eq_zero_iff (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    density s = 0 ↔ 2 ∈ s := by
  exact ⟨fun hz ↦ by_contra fun h2 ↦ (density_pos s hs h2).ne' hz, density_eq_zero_of_two_mem⟩

end Article169.Q11
