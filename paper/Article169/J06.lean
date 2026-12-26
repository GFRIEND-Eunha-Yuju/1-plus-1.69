import Article169.Selberg

/-! Exact minimization of the finite Selberg main term. -/

set_option autoImplicit false
namespace Article169.J06
open Finset Y05

variable {T S : Finset (Finset ℕ)}

/-- The alternating sum of upper sums recovers the coefficient at the empty set. -/
theorem mobius (b : Finset ℕ → ℝ) (h0 : ∅ ∈ T)
    (hd : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T) :
    (∑ u ∈ T, (-1 : ℝ) ^ u.card * ∑ s ∈ T, if u ⊆ s then b s else 0) = b ∅ := by
  have sub (s : Finset ℕ) (hs : s ∈ T) :
      (T.filter fun u => u ⊆ s) = s.powerset := by
    ext u
    rw [mem_filter, mem_powerset]
    exact and_iff_right_of_imp (hd s hs u)
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm, sum_eq_single_of_mem ∅ h0]
  · rw [← sum_filter, sub ∅ h0]
    simp
  intro s hs hne
  rw [← sum_filter, sub s hs, ← sum_mul]
  have hz : (∑ u ∈ s.powerset, (-1 : ℝ) ^ u.card) = 0 := by
    exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty (nonempty_iff_ne_empty.mpr hne)
  rw [hz, zero_mul]

/-- Weighted Cauchy-Schwarz on the signed diagonal coordinates. -/
theorem lower (a : ℕ → ℝ) (T : Finset (Finset ℕ)) (f : Finset ℕ → ℝ)
    (hd : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T)
    (ha : ∀ s ∈ T, ∀ p ∈ s, 0 < a p ∧ a p < 1) (hf : f ∅ = 1) :
    1 / (∑ u ∈ T, g a u) ≤ ∑ s ∈ T, ∑ t ∈ T, f s * f t * rho a (s ∪ t) := by
  rcases T.eq_empty_or_nonempty with h | ⟨s, hs⟩
  · simp [h]
  have h0 := hd s hs ∅ (empty_subset _)
  let F (u : Finset ℕ) := ∑ t ∈ T, if u ⊆ t then f t * rho a t else 0
  have hsum : (∑ u ∈ T, (-1 : ℝ) ^ u.card * F u) = 1 := by
    simpa only [F, hf, rho, prod_empty, mul_one] using
      mobius (fun t => f t * rho a t) h0 hd
  have hc := sq_sum_div_le_sum_sq_div T (fun u => (-1 : ℝ) ^ u.card * F u)
    (g := g a) (fun u hu => g_pos (ha u hu))
  rw [hsum, one_pow] at hc
  rw [diagonal a T f hd ha]
  refine hc.trans_eq (sum_congr rfl fun u _ => ?_)
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num [F]

/-- Extend the coefficients by zero on the missing members of the ambient family. -/
theorem lower_of_subset (a : ℕ → ℝ) (f : Finset ℕ → ℝ)
    (hd : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T)
    (ha : ∀ s ∈ T, ∀ p ∈ s, 0 < a p ∧ a p < 1)
    (hsub : S ⊆ T) (h0 : ∅ ∈ S) (hf : f ∅ = 1) :
    1 / (∑ u ∈ T, g a u) ≤ ∑ s ∈ S, ∑ t ∈ S, f s * f t * rho a (s ∪ t) := by
  let F (s : Finset ℕ) := if s ∈ S then f s else 0
  have cut : (T.filter fun s => s ∈ S) = S := by
    ext s
    rw [mem_filter]
    exact and_iff_right_of_imp fun h => hsub h
  have term (s t : Finset ℕ) :
      F s * F t * rho a (s ∪ t) =
        if s ∈ S then (if t ∈ S then f s * f t * rho a (s ∪ t) else 0) else 0 := by
    by_cases hs : s ∈ S <;> by_cases ht : t ∈ S <;> simp [F, hs, ht]
  refine (lower a T F hd ha (by simp [F, h0, hf])).trans_eq ?_
  simp only [term, sum_ite_irrel, sum_const_zero]
  simp only [← sum_filter, cut]

variable {N r D : ℕ}

/-- Every plan supported at level D pays at least the Selberg main term. -/
theorem main_lower (he : Even N) (v : Quadratic.Plan r)
    (hsub : v.family ⊆ Y15.family r D) :
    ((N / r - r : ℕ) : ℝ) / Selberg.G N r D ≤ X05.main N v := by
  rw [X05.main, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left (lower_of_subset (Y15.a N) v.weight
    (Y15.downward r D) (Y15.a_bounds he r D) hsub v.empty v.unit) (Nat.cast_nonneg _)

/-- The Selberg plan attains the minimum among all plans at this level. -/
theorem optimal (he : Even N) (hD : 1 ≤ D) (v : Quadratic.Plan r)
    (hsub : v.family ⊆ Y15.family r D) :
    X05.main N (Selberg.plan he hD r) ≤ X05.main N v := by
  rw [Selberg.exact_main]
  exact main_lower he v hsub

/-- The price lower bound holds for independent choices of weights on all strict rows. -/
theorem price_le (he : Even N) (v : ∀ r, Quadratic.Plan r)
    (hsub : ∀ r ∈ U15.rows N, (v r).family ⊆ Y15.family r D) :
    Selberg.price N D ≤ ∑ r ∈ U15.rows N, X05.main N (v r) :=
  sum_le_sum fun r hr => main_lower he (v r) (hsub r hr)

end Article169.J06
