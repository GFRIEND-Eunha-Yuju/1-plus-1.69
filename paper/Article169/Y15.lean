import Article169.X05

/-! Divisor-closed Selberg supports and their local density factors. -/
noncomputable section
set_option autoImplicit false
namespace Article169.Y15
open Finset

def family (r D : ℕ) := (primes r).powerset.filter fun s => Sift.modulus s ≤ D

variable {N r D p : ℕ} {s : Finset ℕ}

theorem mem_family : s ∈ family r D ↔ s ⊆ primes r ∧ Sift.modulus s ≤ D := by
  rw [family, mem_filter, mem_powerset]

theorem allowed (hs : s ∈ family r D) : s ⊆ primes r :=
  (mem_family.mp hs).1

theorem all_prime (hs : s ∈ family r D) (hp : p ∈ s) : p.Prime :=
  (mem_filter.mp (allowed hs hp)).2

theorem downward (r D : ℕ) :
    ∀ s ∈ family r D, ∀ t ⊆ s, t ∈ family r D := by
  intro s hs t ht
  have hpos : 0 < Sift.modulus s := prod_pos fun _ hp => (all_prime hs hp).pos
  have hd : Sift.modulus t ∣ Sift.modulus s := prod_dvd_prod_of_subset t s (fun p => p) ht
  exact mem_family.mpr ⟨ht.trans (allowed hs),
    (Nat.le_of_dvd hpos hd).trans (mem_family.mp hs).2⟩

theorem empty_mem (r : ℕ) (hD : 1 ≤ D) : ∅ ∈ family r D := by
  exact mem_family.mpr ⟨empty_subset _, by simpa only [Sift.modulus, prod_empty] using hD⟩

def a (N p : ℕ) : ℝ := (if p ∣ N then (1 : ℝ) else 2) / p

theorem density_eq_prod (N : ℕ) (s : Finset ℕ) :
    X05.density N s = ∏ p ∈ s, a N p := rfl

/-- At 2 the two excluded classes coincide when N is even. -/
theorem a_mem_Ioo (he : Even N) (hp : p.Prime) : a N p ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold a
  refine ⟨div_pos (by split <;> norm_num) hpos, (div_lt_one hpos).mpr ?_⟩
  split
  · exact_mod_cast hp.one_lt
  · rename_i hd
    have hne : p ≠ 2 := fun h => hd (h.symm ▸ even_iff_two_dvd.mp he)
    exact_mod_cast hp.two_le.lt_of_ne hne.symm

theorem a_bounds (he : Even N) (r D : ℕ) :
    ∀ s ∈ family r D, ∀ p ∈ s, 0 < a N p ∧ a N p < 1 :=
  fun _ hs _ hp => a_mem_Ioo he (all_prime hs hp)

end Article169.Y15
