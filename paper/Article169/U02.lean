import Article169.Progressions

/-! Finite comparison of the sieve density with the Mertens product. -/
set_option autoImplicit false
noncomputable section

namespace Article169.U02

theorem interval_product (m : ℕ) (hm : 2 ≤ m) :
    (∏ n ∈ Finset.Icc 3 m, cFactor n) =
      (1 : ℝ) / 2 * ((m : ℝ) / (m - 1)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty_of_lt (show (2 : ℕ) < 3 by decide)]
    norm_num
  | succ m hm ih =>
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hpos : 0 < (m : ℝ) := by linarith
    have hsub : 0 < (m : ℝ) - 1 := by linarith
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ hm), ih, cFactor,
      Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    field_simp
    ring

theorem density_factorization (s : Finset ℕ) (hs : ∀ p ∈ s, 2 < p) :
    Q11.density s = (∏ p ∈ s, cFactor p) * ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
  rw [Q11.density, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have h : (2 : ℝ) < p := by exact_mod_cast hs p hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  unfold cFactor
  field_simp
  ring

private theorem mertens_pos (s : Finset ℕ) (hs : ∀ p ∈ s, 2 < p) :
    0 < ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
  refine Finset.prod_pos fun p hp => ?_
  have h : (2 : ℝ) < p := by exact_mod_cast hs p hp
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

/-- Retain the endpoint gain for any upper bound on the set. -/
theorem density_ge_endpoint (s : Finset ℕ) (m : ℕ) (hm : 2 ≤ m)
    (hs : ∀ p ∈ s, 2 < p) (hu : ∀ p ∈ s, p ≤ m) :
    (1 : ℝ) / 2 * ((m : ℝ) / (m - 1)) * (∏ p ∈ s, (1 - 1 / (p : ℝ))) ≤
      Q11.density s := by
  rw [density_factorization s hs, ← interval_product m hm]
  apply mul_le_mul_of_nonneg_right _ (mertens_pos s hs).le
  have hsub : s ⊆ Finset.Icc 3 m :=
    fun p hp => Finset.mem_Icc.mpr ⟨hs p hp, hu p hp⟩
  apply Finset.prod_le_prod_of_subset_of_le_one₀ hsub
  · intro n hn
    have h : (3 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hsq : (1 : ℝ) ≤ ((n : ℝ) - 1)^2 := one_le_pow₀ (by linarith)
    exact sub_nonneg.mpr (div_le_self zero_le_one hsq)
  · intro n _ _
    exact sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))

/-- No primality assumption is needed for the factor one half. -/
theorem density_ge_half (s : Finset ℕ) (hs : ∀ p ∈ s, 2 < p) :
    (1 : ℝ) / 2 * (∏ p ∈ s, (1 - 1 / (p : ℝ))) ≤ Q11.density s := by
  let m := max 2 (s.sup id)
  have hm : 2 ≤ m := le_max_left _ _
  have hu : ∀ p ∈ s, p ≤ m :=
    fun _ hp => le_trans (Finset.le_sup (f := id) hp) (le_max_right _ _)
  refine le_trans ?_ (density_ge_endpoint s m hm hs hu)
  apply mul_le_mul_of_nonneg_right _ (mertens_pos s hs).le
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact le_mul_of_one_le_right (by norm_num)
    ((one_le_div (by linarith : 0 < (m : ℝ) - 1)).mpr (by linarith))

/-- Use the certified odd prime product through 101 and telescope the tail. -/
theorem density_gt_mertens (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) (h2 : 2 ∉ s) :
    (657 : ℝ) / 1010 * (∏ p ∈ s, (1 - 1 / (p : ℝ))) < Q11.density s := by
  have hs : ∀ p ∈ s, 2 < p := fun p h =>
    lt_of_le_of_ne (hp p h).two_le (fun he => h2 (he.symm ▸ h))
  rw [density_factorization s hs]
  apply mul_lt_mul_of_pos_right _ (mertens_pos s hs)
  have front := P12.finite (s.filter fun n => n ≤ 101) (by
    intro n hn
    obtain ⟨h, hl⟩ := Finset.mem_filter.mp hn
    exact ⟨hp n h, hs n h, hl⟩)
  have tail := P11.telescoping (s.filter fun n => ¬ n ≤ 101) (by
    intro n hn
    exact Nat.lt_of_not_ge (Finset.mem_filter.mp hn).2)
  calc
    (657 : ℝ) / 1010 = 657 / 1000 * (100 / 101) := by norm_num
    _ < _ := (mul_lt_mul_of_pos_right front (by norm_num : (0 : ℝ) < 100 / 101)).trans_le
      ((mul_le_mul_of_nonneg_left tail (le_trans (by norm_num) front.le)).trans_eq
        (Finset.prod_filter_mul_prod_filter_not s (fun n => n ≤ 101) cFactor))

theorem small_density_gt_mertens {N : ℕ} (he : Even N) (c : ℝ) :
    (657 : ℝ) / 1010 * (∏ p ∈ Sift.small N c, (1 - 1 / (p : ℝ))) <
      Q11.density (Sift.small N c) := by
  apply density_gt_mertens _ (Sift.is_prime N c)
  exact fun h => (Finset.mem_filter.mp h).2.2 (even_iff_two_dvd.mp he)

end Article169.U02
