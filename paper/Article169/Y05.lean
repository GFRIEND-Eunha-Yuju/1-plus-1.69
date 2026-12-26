import Article169.X05

/-! Finite Selberg diagonalization on a downward closed family. -/

noncomputable section
namespace Article169.Y05
open Finset

def rho (a : ℕ → ℝ) (s : Finset ℕ) := ∏ p ∈ s, a p

def g (a : ℕ → ℝ) (s : Finset ℕ) := ∏ p ∈ s, (a p / (1 - a p))

variable {a : ℕ → ℝ} {s t : Finset ℕ}

theorem g_pos (ha : ∀ p ∈ s, 0 < a p ∧ a p < 1) : 0 < g a s :=
  prod_pos fun p hp => div_pos (ha p hp).1 (sub_pos.mpr (ha p hp).2)

/-- Expand the reciprocal density by choosing a subset of local factors. -/
theorem sum_inv_g (ha : ∀ p ∈ s, 0 < a p) :
    (∑ u ∈ s.powerset, (g a u)⁻¹) = (rho a s)⁻¹ := by
  simp only [g, rho, ← prod_inv_distrib]
  rw [← prod_one_add]
  refine prod_congr rfl fun p hp => ?_
  rw [inv_div, sub_div, div_self (ha p hp).ne', one_div]
  ring

/-- The intersection accounts for the factors counted twice in the product. -/
theorem rho_union (ha : ∀ p ∈ s ∩ t, 0 < a p) :
    rho a (s ∪ t) = rho a s * rho a t * ∑ u ∈ (s ∩ t).powerset, (g a u)⁻¹ := by
  have hpos : 0 < rho a (s ∩ t) := prod_pos ha
  have hprod : rho a (s ∪ t) * rho a (s ∩ t) = rho a s * rho a t := by
    unfold rho
    rw [prod_union_inter]
  rw [sum_inv_g ha, ← hprod, mul_inv_cancel_right₀ hpos.ne']

/-- Downward closure includes every subset of each pairwise intersection. -/
theorem diagonal (a : ℕ → ℝ) (T : Finset (Finset ℕ)) (f : Finset ℕ → ℝ)
    (hd : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T)
    (ha : ∀ s ∈ T, ∀ p ∈ s, 0 < a p ∧ a p < 1) :
    (∑ s ∈ T, ∑ t ∈ T, f s * f t * rho a (s ∪ t)) =
      ∑ u ∈ T, (∑ s ∈ T, if u ⊆ s then f s * rho a s else 0) ^ 2 / g a u := by
  symm
  simp only [sq, div_eq_mul_inv, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have hst : T.filter (fun u => u ⊆ s ∧ u ⊆ t) = (s ∩ t).powerset := by
    ext u
    rw [mem_filter, mem_powerset, subset_inter_iff]
    exact and_iff_right_of_imp fun h => hd s hs u h.1
  have hp : ∀ p ∈ s ∩ t, 0 < a p :=
    fun p h => (ha s hs p (mem_inter.mp h).1).1
  rw [rho_union hp, ← hst, ← mul_assoc, mul_sum, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases hus : u ⊆ s <;> by_cases hut : u ⊆ t <;>
    simp only [hus, hut, ite_true, ite_false, true_and, false_and, mul_zero, zero_mul]
  ring

end Article169.Y05
