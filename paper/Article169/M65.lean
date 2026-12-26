import Article169.M50

/-! Transfer the capped prime sums to the first, second and fourth moments. -/
noncomputable section
set_option autoImplicit false
namespace Article169.M65
open Article169.M50 Finset Real Y05 Y15

variable {N : ℕ}

/-- The additional primes of the support have zero weight. -/
theorem sum_S_eq (N : ℕ) (f : ℕ → ℝ) (hf : ∀ p, t N p = 0 → f p = 0) :
    (∑ p ∈ S N, f p) = ∑ p ∈ (Level.cap N).primesLE, f p := by
  symm
  refine sum_subset ?_ ?_
  · intro p hp
    by_cases h : p = 2
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert.mpr (.inr (mem_union_left _ (mem_erase.mpr ⟨h, hp⟩)))
  · intro p hp hout
    have hprime : p.Prime := by
      rcases mem_insert.mp hp with rfl | hb
      · exact Nat.prime_two
      rcases mem_union.mp hb with hs | hd
      · exact Nat.prime_of_mem_primesLE (mem_erase.mp hs).2
      · exact X02.divisor_prime hd
    exact hf p (ite_eq_right fun h => hout (Nat.mem_primesLE.mpr ⟨h, hprime⟩))

/-- A prime dividing N removes exactly one of the two residue classes. -/
theorem mu_eq (N : ℕ) :
    mu N (S N) = W N 1 - ∑ p ∈ (Level.cap N).primesLE with p ∣ N, t N p / p := by
  rw [mu, sum_S_eq N _ (fun p h => by simp [h]), W, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ∣ N <;> simp [a, hp] <;> ring

private theorem a_le (N p : ℕ) : a N p ≤ 2 / (p : ℝ) :=
  div_le_div_of_nonneg_right (by split <;> norm_num) (Nat.cast_nonneg p)

theorem V_le_W (N : ℕ) : V N (S N) ≤ W N 2 := by
  rw [V, sum_S_eq N _ (fun p h => by simp [v, h]), W]
  refine sum_le_sum fun p _ => ?_
  have ha : 0 ≤ a N p := div_nonneg (by split <;> norm_num) (Nat.cast_nonneg p)
  unfold v
  refine (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) ha) (sub_le_self _ ha)).trans ?_
  exact (mul_le_mul_of_nonneg_left (a_le N p) (sq_nonneg _)).trans_eq (mul_comm _ _)

theorem K_le_W (N : ℕ) : K N (S N) ≤ W N 4 := by
  rw [K, sum_S_eq N _ (fun p h => by simp [k, h]), W]
  refine sum_le_sum fun p _ => ?_
  unfold k
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (a_le N p) (by positivity)

/-- The numerical bounds for the truncated Selberg moments. -/
theorem bounds (_hn : threshold ≤ N) (_he : Even N)
    (h₁ : 1.9995 ≤ W N 1) (h₂ : W N 2 ≤ 1.001) (h₄ : W N 4 ≤ 0.51)
    (hd : (∑ p ∈ (Level.cap N).primesLE with p ∣ N, t N p / p) ≤ 0.0001) :
    1.999 ≤ mu N (S N) ∧ V N (S N) ≤ 1.001 ∧ K N (S N) ≤ 0.51 := by
  refine ⟨?_, (V_le_W N).trans h₂, (K_le_W N).trans h₄⟩
  rw [mu_eq]
  linarith only [h₁, hd]

end Article169.M65
