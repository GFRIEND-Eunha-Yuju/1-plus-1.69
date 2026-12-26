import Article169.M50

/-! A fourth-degree majorant for the truncated Selberg mass. -/

namespace Article169.M55
open Article169.M50 Finset Real Y05 Y15

variable {N D r p : ℕ} {u : Finset ℕ}

/-- Every coordinate of the enlarged set is prime. -/
theorem S_prime (hp : p ∈ S N) : p.Prime := by
  rcases mem_insert.mp hp with rfl | h
  · exact Nat.prime_two
  rcases mem_union.mp h with h | h
  · exact (Nat.mem_primesLE.mp (mem_erase.mp h).2).2
  · exact X02.divisor_prime h

/-- A prime in an admissible support is bounded by its modulus. -/
theorem prime_le_cap (hu : D ≤ Level.cap N) (h : u ∈ family r D) (hp : p ∈ u) :
    p ≤ Level.cap N := by
  have hs := downward r D u h {p} (singleton_subset_iff.mpr hp)
  have hpD : p ≤ D := by simpa [Sift.modulus] using (mem_family.mp hs).2
  exact hpD.trans hu

theorem family_subset (hu : D ≤ Level.cap N) (r : ℕ) :
    family r D ⊆ (S N).powerset := by
  intro u h
  refine mem_powerset.mpr fun p hp => ?_
  by_cases h2 : p = 2
  · exact mem_insert.mpr (Or.inl h2)
  exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr
    ⟨h2, Nat.mem_primesLE.mpr ⟨prime_le_cap hu h hp, all_prime h hp⟩⟩))

/-- On the truncated family the coordinate sum is the normalized log modulus. -/
theorem sum_t_le (hn : threshold ≤ N) (hd : 1 ≤ D) (hu : D ≤ Level.cap N)
    (h : u ∈ family r D) : ∑ p ∈ u, t N p ≤ 1 := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hT : 0 < T N := by unfold T; linarith only [Sector.at_tower hn]
  have hlog : log D ≤ T N := by
    have hD : (0 : ℝ) < D := by exact_mod_cast hd
    have hl := log_le_log hD ((Nat.cast_le.mpr hu).trans (Level.cap_le N))
    rwa [log_rpow hN] at hl
  have hm : 0 < Sift.modulus u := prod_pos fun p hp => (all_prime h hp).pos
  have hnz : ∀ p ∈ u, (p : ℝ) ≠ 0 := fun p hp => by exact_mod_cast (all_prime h hp).ne_zero
  calc
    _ = ∑ p ∈ u, log p / T N := sum_congr rfl fun p hp => ite_eq_left (prime_le_cap hu h hp)
    _ = log (Sift.modulus u) / T N := by
      rw [← sum_div, ← log_prod hnz, Sift.modulus, Nat.cast_prod]
    _ ≤ 1 := (div_le_one hT).mpr ((log_le_log (by exact_mod_cast hm)
      (Nat.cast_le.mpr (mem_family.mp h).2)).trans hlog)

/-- The truncated family lies in the lower tail of the centered sum. -/
theorem y_le (hn : threshold ≤ N) (hd : 1 ≤ D) (hu : D ≤ Level.cap N)
    (hmu : 1.999 ≤ mu N (S N)) (h : u ∈ family r D) :
    y N (S N) u ≤ -0.999 := by
  unfold y
  linarith only [sum_t_le hn hd hu h, hmu]

/-- The quadratic inside the square is at least one throughout the lower tail. -/
theorem Q_ge_one {x : ℝ} (hx : x ≤ -0.999) : 1 ≤ Q x := by
  unfold Q
  apply one_le_pow₀
  nlinarith only [hx, sq_nonneg (x + 0.999)]

/-- Majorize the truncated mass and extend the nonnegative sum to the powerset. -/
theorem G_le (hn : threshold ≤ N) (hd : 1 ≤ D) (hu : D ≤ Level.cap N)
    (hmu : 1.999 ≤ mu N (S N)) (he : Even N) (r : ℕ) :
    Selberg.G N r D ≤ ∑ u ∈ (S N).powerset, g (a N) u * Q (y N (S N) u) := by
  calc
    _ ≤ ∑ u ∈ family r D, g (a N) u * Q (y N (S N) u) := by
      refine sum_le_sum fun u h => ?_
      exact le_mul_of_one_le_right (g_pos (a_bounds he r D u h)).le
        (Q_ge_one (y_le hn hd hu hmu h))
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (family_subset hu r) fun u h _ => ?_
      have hg : 0 < g (a N) u :=
        g_pos fun _ hp => a_mem_Ioo he (S_prime (mem_powerset.mp h hp))
      exact mul_nonneg hg.le (sq_nonneg _)

end Article169.M55
