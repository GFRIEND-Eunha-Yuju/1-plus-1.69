import Article169.Joint

/-! Totient-weighted Cauchy bounds for pooled sieve remainders. -/

noncomputable section
namespace Article169.U12

open Sift

def discrepancy (N : ℕ) (w : ℕ → ℝ) (M : ℝ) (d : ℕ) : ℝ :=
  ap N w d - M / (Nat.totient d : ℝ)

private theorem discrepancy_zero (N : ℕ) (w : ℕ → ℝ) (M : ℝ) :
    discrepancy N w M 0 = 0 := by
  simp only [discrepancy, Nat.totient_zero, Nat.cast_zero, div_zero, sub_zero, ap]
  refine Finset.sum_eq_zero fun p hp ↦ ite_eq_right ?_
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  exact fun h ↦ hlt.ne (Nat.modEq_zero_iff.mp h)

/-- Arbitrary indexed support, including repeated moduli. Modulus zero contributes zero. -/
theorem total_cauchy {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (N : ℕ) (w : ℕ → ℝ) (M : ℝ) :
    (∑ i ∈ s, |discrepancy N w M (d i)|) ^ 2 ≤
      (∑ i ∈ s, (Nat.totient (d i) : ℝ) * discrepancy N w M (d i) ^ 2) *
      ∑ i ∈ s, 1 / (Nat.totient (d i) : ℝ) := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)) ?_
  intro i _
  rw [sq_abs]
  by_cases hi : d i = 0
  · simp [hi, discrepancy_zero]
  have hφ : (Nat.totient (d i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Nat.totient_eq_zero.mp hi)
  rw [mul_comm (Nat.totient (d i) : ℝ), mul_assoc, mul_one_div, div_self hφ, mul_one]

/-- Zero weights and unit main mass attain equality in the absolute sum bound. -/
theorem total_cauchy_eq_zero_weight {ι : Type*} (s : Finset ι) (d : ι → ℕ) (N : ℕ) :
    (∑ i ∈ s, |discrepancy N (fun _ ↦ 0) 1 (d i)|) ^ 2 =
      (∑ i ∈ s, (Nat.totient (d i) : ℝ) * discrepancy N (fun _ ↦ 0) 1 (d i) ^ 2) *
      ∑ i ∈ s, 1 / (Nat.totient (d i) : ℝ) := by
  have h (x : ℝ) : x * (1 / x) ^ 2 = 1 / x := by
    by_cases hx : x = 0
    · simp [hx]
    rw [one_div, sq, mul_inv_cancel_left₀ hx]
  have ha (n : ℕ) : |1 / (n : ℝ)| = 1 / (n : ℝ) := abs_of_nonneg (by positivity)
  simp only [discrepancy, ap, ite_self, Finset.sum_const_zero, zero_sub, abs_neg, ha, neg_sq, h]
  rw [sq]

/-- The second moment on a family of subsets, with no truncation convention. -/
def energy (T : Finset (Finset ℕ)) (N : ℕ) (w : ℕ → ℝ) (M : ℝ) : ℝ :=
  ∑ t ∈ T, (Nat.totient (modulus t) : ℝ) * discrepancy N w M (modulus t) ^ 2

/-- The same constant applies to any selection of inclusion-exclusion terms. -/
theorem signed_cauchy (T : Finset (Finset ℕ)) (N : ℕ) (w : ℕ → ℝ) (M : ℝ) :
    (∑ t ∈ T, (-1 : ℝ) ^ t.card * discrepancy N w M (modulus t)) ^ 2 ≤
      energy T N w M * ∑ t ∈ T, 1 / (Nat.totient (modulus t) : ℝ) := by
  refine le_trans ?_ (total_cauchy T modulus N w M)
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem remainder_sq_le (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (M : ℝ) :
    remainder N s w M ^ 2 ≤
      energy s.powerset N w M * ∑ t ∈ s.powerset, 1 / (Nat.totient (modulus t) : ℝ) :=
  signed_cauchy s.powerset N w M

/-- Exact reciprocal totient mass on the full powerset of a finite prime set. -/
theorem sum_inv_totient (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∑ t ∈ s.powerset, 1 / (Nat.totient (modulus t) : ℝ)) =
      ∏ p ∈ s, (1 + 1 / ((p : ℝ) - 1)) := by
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hp : ∀ p ∈ t, p.Prime := fun p h ↦ hs p (Finset.mem_powerset.mp ht h)
  have hpos : 0 < ∏ p ∈ t, p := Finset.prod_pos fun p h ↦ (hp p h).pos
  rw [modulus, Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_prod hp,
    Nat.div_self hpos, one_mul, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
  congr 1
  exact Finset.prod_congr rfl fun p h ↦ by rw [Nat.cast_sub (hp p h).one_le, Nat.cast_one]

theorem remainder_sq_le_prod (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (M : ℝ)
    (hs : ∀ p ∈ s, p.Prime) :
    remainder N s w M ^ 2 ≤
      energy s.powerset N w M * ∏ p ∈ s, (1 + 1 / ((p : ℝ) - 1)) := by
  rw [← sum_inv_totient s hs]
  exact remainder_sq_le N s w M

/-- A sufficient second-moment budget for the pooled lower bound. -/
theorem pooled_of_energy (N : ℕ) (er M : ℝ)
    (h : (R - 18 * er) * H N +
      Real.sqrt (energy (small N ordinary).powerset N (Joint.combined N) M *
        ∏ p ∈ small N ordinary, (1 + 1 / ((p : ℝ) - 1))) ≤
      M * Q11.density (small N ordinary)) :
    Joint.Pooled N er := by
  apply (Joint.pooled_iff N er M).mpr
  have hsq := remainder_sq_le_prod N _ (Joint.combined N) M (is_prime N ordinary)
  have habs := Real.le_sqrt_of_sq_le ((sq_abs _).le.trans hsq)
  linarith only [h, (abs_le.mp habs).1]

end Article169.U12
