import Article169.Dilate
import Article169.Selberg
import Article169.Credit

/-! Cancellation of the singular series against the Selberg product at odd primes. -/
noncomputable section
set_option autoImplicit false
namespace Article169.Z09
open Finset

private theorem base_pos (N : ℕ) {p : ℕ} (hp : 2 < p) : 0 < 1 - Y15.a N p := by
  have h : (2 : ℝ) < p := by exact_mod_cast hp
  unfold Y15.a
  refine sub_pos.mpr ((div_lt_one (by linarith)).mpr ?_)
  split <;> linarith

/-- The divisor correction compensates for the coincidence of the two excluded classes. -/
theorem local_cancel (N : ℕ) {p : ℕ} (hp : 2 < p) :
    cFactor p * (if p ∣ N then ((p : ℝ) - 1) / (p - 2) else 1) *
      (1 - Y15.a N p)⁻¹ = X02.factor p ^ 2 := by
  have h : (2 : ℝ) < p := by exact_mod_cast hp
  have h₀ : 0 < (p : ℝ) := by linarith
  have h₁ : 0 < (p : ℝ) - 1 := by linarith
  have h₂ : 0 < (p : ℝ) - 2 := by linarith
  have hb : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  rw [X02.factor, inv_pow, ← div_eq_mul_inv, ← one_div (_ ^ 2),
    div_eq_div_iff (base_pos N hp).ne' (pow_ne_zero 2 hb.ne')]
  unfold cFactor Y15.a
  by_cases hd : p ∣ N <;> simp only [hd, ↓reduceIte] <;> field_simp <;> ring

/-- The finite singular factors give exact cancellation before replacing their product by C2. -/
theorem finite_cancel (N : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, 2 < p) :
    (∏ p ∈ S, cFactor p) * (∏ p ∈ S with p ∣ N, ((p : ℝ) - 1) / (p - 2)) *
      (∏ p ∈ S, (1 - Y15.a N p)⁻¹) = (∏ p ∈ S, X02.factor p) ^ 2 := by
  rw [prod_filter, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_pow]
  exact prod_congr rfl fun p hp => local_cancel N (hs p hp)

/-- An odd prime support covering the odd prime factors of N absorbs the full singular series. -/
theorem cancel (N : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 2 < p)
    (hcover : X02.divisors N ⊆ S) :
    CN N * (∏ p ∈ S, (1 - Y15.a N p)⁻¹) ≤ (∏ p ∈ S, X02.factor p) ^ 2 := by
  have ho : ∀ p ∈ S, 2 < p := fun p hp => (hs p hp).2
  have sub : X02.divisors N ⊆ S.filter (fun p => p ∣ N) := fun _ hp =>
    mem_filter.mpr ⟨hcover hp, Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1⟩
  have hcorr (p : ℕ) (hp : p ∈ S) : 1 ≤ ((p : ℝ) - 1) / (p - 2) := by
    have h : (2 : ℝ) < p := by exact_mod_cast ho p hp
    exact (one_le_div (by linarith)).mpr (by linarith)
  have hc := Moment.finite_ge_c2 S hs
  have hnonneg : 0 ≤ ∏ p ∈ S, cFactor p := le_trans (by norm_num) (P13.c2.le.trans hc)
  rw [← finite_cancel N S ho, CN]
  refine mul_le_mul_of_nonneg_right (mul_le_mul hc ?_ ?_ hnonneg)
    (prod_nonneg fun p hp => (inv_pos.mpr (base_pos N (ho p hp))).le)
  · exact prod_le_prod_of_subset_of_one_le₀ sub
      (fun p hp => zero_le_one.trans (hcorr p (hcover hp)))
      (fun p hp _ => hcorr p (mem_filter.mp hp).1)
  · exact prod_nonneg fun p hp => zero_le_one.trans (hcorr p (hcover hp))

/-- A pointwise covering hypothesis suffices without naming the prime factor set. -/
theorem cancel_of_dvd {N : ℕ} {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ 2 < p)
    (hcover : ∀ p : ℕ, p.Prime → 2 < p → p ∣ N → p ∈ S) :
    CN N * (∏ p ∈ S, (1 - Y15.a N p)⁻¹) ≤ (∏ p ∈ S, X02.factor p) ^ 2 := by
  refine cancel N S hs fun p hp => ?_
  obtain ⟨hfac, ho⟩ := mem_filter.mp hp
  exact hcover p (Nat.prime_of_mem_primeFactors hfac) ho (Nat.dvd_of_mem_primeFactors hfac)

end Article169.Z09
