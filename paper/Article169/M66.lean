import Article169.M50

/-! Compare the third centered moment with the cubic prime sum.
Primes dividing the target lose one residue class. The remaining error
is quadratic in the local density. -/

set_option autoImplicit false
open scoped Classical

namespace Article169.M66
open M50 Finset Real Y15

variable {N p : ℕ}

/-- The logarithmic coordinate is normalized by the unfloored cutoff. -/
theorem t_bounds (hn : threshold ≤ N) (p : ℕ) : 0 ≤ t N p ∧ t N p ≤ 1 := by
  have hN : 0 < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hT : 0 < T N := by
    unfold T
    linarith only [Sector.at_tower hn]
  unfold t
  split
  · rename_i hp
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · simp
    have hl : log p ≤ T N := by
      have h := log_le_log (by exact_mod_cast hp0 : (0 : ℝ) < p)
        ((Nat.cast_le.mpr hp).trans (Level.cap_le N))
      rwa [log_rpow hN] at h
    exact ⟨div_nonneg (log_nonneg (by exact_mod_cast hp0)) hT.le, (div_le_one hT).mpr hl⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- The extra primes in the support have zero coordinate and contribute nothing. -/
theorem C_eq_sum (N : ℕ) :
    C N (S N) = ∑ p ∈ (Level.cap N).primesLE, c N p := by
  symm
  refine sum_subset ?_ ?_
  · intro p hp
    by_cases h : p = 2
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨h, hp⟩))
  · intro p hp hout
    have hpr : p.Prime := by
      rcases mem_insert.mp hp with rfl | hb
      · exact Nat.prime_two
      rcases mem_union.mp hb with ha | hd
      · exact Nat.prime_of_mem_primesLE (mem_erase.mp ha).2
      · exact X02.divisor_prime hd
    have h : ¬p ≤ Level.cap N := fun hle => hout (Nat.mem_primesLE.mpr ⟨hle, hpr⟩)
    simp [c, t, h]

/-- Separate the missing residue class from the loss in the two centering factors. -/
theorem pointwise_loss (hn : threshold ≤ N) (he : Even N) (hp : p.Prime) :
    (2 / (p : ℝ)) * t N p ^ 3 - c N p ≤
      (if p ∣ N then t N p / p else 0) + 12 * t N p / (p : ℝ)^2 := by
  obtain ⟨ht, ht'⟩ := t_bounds hn p
  have ht3 : t N p ^ 3 ≤ t N p := pow_le_of_le_one ht ht' (by decide)
  have ha : 0 < a N p := (a_mem_Ioo he hp).1
  have hu : a N p ≤ 2 / (p : ℝ) := by
    unfold a
    exact div_le_div_of_nonneg_right (by split <;> norm_num) (Nat.cast_nonneg p)
  have hd : 2 / (p : ℝ) * t N p ^ 3 - a N p * t N p ^ 3 ≤
      if p ∣ N then t N p / p else 0 := by
    unfold a
    split
    · calc
        _ = t N p ^ 3 / p := by ring
        _ ≤ _ := div_le_div_of_nonneg_right ht3 (Nat.cast_nonneg p)
    · exact (sub_self _).le
  have hc : a N p * t N p ^ 3 - c N p ≤ 12 * t N p / (p : ℝ)^2 := by
    calc
      _ = 3 * t N p ^ 3 * a N p ^ 2 - 2 * t N p ^ 3 * a N p ^ 3 := by
        unfold c
        ring
      _ ≤ 3 * t N p ^ 3 * a N p ^ 2 := sub_le_self _ (by positivity)
      _ ≤ 3 * t N p * (2 / (p : ℝ)) ^ 2 := by gcongr
      _ = _ := by ring
  exact (sub_add_sub_cancel _ _ _).symm.le.trans (add_le_add hd hc)

/-- A comparison with separate divisor and prime-square errors. -/
theorem C_comparison (hn : threshold ≤ N) (he : Even N) :
    W N 3 - C N (S N) ≤
      (∑ p ∈ (Level.cap N).primesLE with p ∣ N, t N p / p) +
      12 * ∑ p ∈ (Level.cap N).primesLE, t N p / (p : ℝ)^2 := by
  rw [W, C_eq_sum, ← sum_sub_distrib, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_div_assoc]
  exact pointwise_loss hn he (Nat.prime_of_mem_primesLE hp)

/-- The cubic main term dominates both error sums. -/
theorem C_lower_6647 (hn : threshold ≤ N) (he : Even N) (hw : 0.666 ≤ W N 3)
    (hd : (∑ p ∈ (Level.cap N).primesLE with p ∣ N, t N p / p) ≤ 0.0001)
    (hs : (∑ p ∈ (Level.cap N).primesLE, t N p / (p : ℝ)^2) ≤ 0.0001) :
    0.6647 ≤ C N (S N) := by
  linarith only [C_comparison hn he, hw, hd, hs]

/-- The rounded lower bound for the third moment. -/
theorem C_lower (hn : threshold ≤ N) (he : Even N) (hw : 0.666 ≤ W N 3)
    (hd : (∑ p ∈ (Level.cap N).primesLE with p ∣ N, t N p / p) ≤ 0.0001)
    (hs : (∑ p ∈ (Level.cap N).primesLE, t N p / (p : ℝ)^2) ≤ 0.0001) :
    0.66 ≤ C N (S N) := by
  exact le_trans (by norm_num) (C_lower_6647 hn he hw hd hs)

end Article169.M66
