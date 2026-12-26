import Article169.Separated

/-! Exact evaluation of the early quadratic form at the progression density. -/

set_option autoImplicit false
open scoped Classical

namespace Article169.I08
open Separated Finset Sift G19 Y05 Z13

variable {N D q : ℕ} {u : Finset ℕ}

private theorem early_prime (hq : q ∈ early N) : q.Prime :=
  (mem_filter.mp (mem_filter.mp hq).1).2

/-- The modulus of an eligible set is coprime to N and has density given by the product. -/
theorem density_modulus (hu : u ⊆ early N) :
    density N (modulus u) = Weighted.x N * rho a u := by
  have hp : ∀ p ∈ u, Nat.Prime p := fun _ h => early_prime (hu h)
  have hc : N.Coprime (modulus u) :=
    Nat.coprime_prod_right_iff.mpr fun p h =>
      ((hp p h).coprime_iff_not_dvd.mpr (mem_filter.mp (hu h)).2).symm
  rw [density, ite_eq_left hc.symm, rho_eq hp, mul_one_div]

/-- Marks dividing N vanish. Inserting an existing mark leaves the modulus unchanged. -/
theorem density_marks (hu : u ⊆ early N) :
    (∑ q ∈ primes (Cut.low N), density N (Nat.lcm q (modulus u))) =
      Weighted.x N * ∑ q ∈ early N, rho a (insert q u) := by
  have sub : early N ⊆ primes (Cut.low N) := filter_subset _ _
  rw [← sum_subset sub (by
    intro q hq ho
    have hc : ¬(Nat.lcm q (modulus u)).Coprime N := by
      intro h
      exact ho (mem_filter.mpr ⟨hq, (mem_filter.mp hq).2.coprime_iff_not_dvd.mp
        (h.of_dvd_left (Nat.dvd_lcm_left _ _))⟩)
    rw [density, ite_eq_right hc]), mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have hp : ∀ p ∈ ({q} : Finset ℕ), Nat.Prime p := by simpa using early_prime hq
  have eq : Nat.lcm q (modulus u) = modulus (insert q u) := by
    simpa only [modulus, prod_singleton, singleton_union] using
      V07.lcm_modulus_union hp (fun p (h : p ∈ u) => early_prime (hu h))
  rw [eq]
  exact density_modulus (insert_subset_iff.mpr ⟨hq, hu⟩)

/-- Restrict both weights to their support before evaluating the unmarked and marked terms. -/
theorem earlyForm_quad (N D : ℕ) :
    earlyForm N D (weights N D) (density N) =
      18 * Weighted.x N * quad N D
        (fun u => rho a u - ∑ q ∈ early N, rho a (insert q u)) := by
  have sub : support N D ⊆ Y15.family (Cut.low N) D := filter_subset _ _
  unfold earlyForm
  dsimp only
  rw [← sum_subset sub (by intro s _ hs; simp [weights, hs]), quad, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [← sum_subset sub (by intro t _ ht; simp [weights, ht]), mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hu : s ∪ t ⊆ early N := union_subset (mem_filter.mp hs).2 (mem_filter.mp ht).2
  rw [weights, weights, ite_eq_left hs, ite_eq_left ht, G05.unmarked_eq (sub hs) (sub ht),
    density_modulus hu, density_marks hu]
  ring

theorem marked_quad (he : Even N) (D : ℕ) :
    quad N D (fun u => ∑ q ∈ early N, rho a (insert q u)) =
      ∑ q ∈ early N, energy N D q := by
  simp only [quad, mul_sum]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun q hq => early_mark he hq D

/-- The normalized early penalty is the deficit in mean support cardinality. -/
theorem energy_deficit (he : Even N) (D : ℕ) :
    (∑ q ∈ early N, energy N D q) = deficit N D / G (support N D) := by
  rw [energy_sum he, deficit]
  by_cases hg : G (support N D) = 0
  · simp [hg]
  field_simp

theorem earlyForm_eq (he : Even N) (hd : 1 ≤ D) :
    earlyForm N D (weights N D) (density N) =
      18 * Weighted.x N / G (support N D) * (1 - deficit N D) := by
  have h : quad N D (fun u => rho a u - ∑ q ∈ early N, rho a (insert q u)) =
      quad N D (rho a) - quad N D (fun u => ∑ q ∈ early N, rho a (insert q u)) := by
    simp only [quad, mul_sub, sum_sub_distrib]
  rw [earlyForm_quad, h, base he hd, marked_quad he, energy_deficit he]
  ring

end Article169.I08
