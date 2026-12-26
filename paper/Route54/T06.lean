import Route53.Ideal53

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.T06
open Core53 Kernel53 Sift Finset Mertens52 GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170.Wire

variable {N q : ℕ} {c D : ℝ} {up : Bool}

/-- The fixed product includes every prime strictly below the split. -/
def W : ℕ := modulus (primes start)

private theorem pow_step {a b j : ℕ} (ha : a ≤ E j 14000) (hb : b ≤ E j 14000) :
    a ^ b ≤ E (j + 2) 14000 := by
  let u := E j 14000
  have h : u ≤ 2 ^ u := Nat.lt_two_pow_self.le
  have h' : u ≤ 10 ^ u := h.trans (Nat.pow_le_pow_left (by decide) _)
  rw [E_step (j+1), E_step j]
  refine (Nat.pow_le_pow_left (ha.trans h') b).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul h (hb.trans h)).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

private theorem start_le : start ≤ E 2 14000 := by
  have h : Monotone (E 2) := by
    intro x y hxy
    rw [E_step 1 x, E_step 1 y, E_one, E_one]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hxy)
  exact h (by decide : 10000 ≤ 14000)

attribute [local irreducible] Mertens52.start

theorem W_pow : W ^ 100000 ≤ threshold := by
  have hs := (P20.steps 14000 (by decide)).monotone
  have hW : W ≤ E 4 14000 := by
    have hsub : primes start ⊆ range start := filter_subset _ _
    have hc := card_le_card hsub
    rw [card_range] at hc
    calc
      W ≤ ∏ _p ∈ primes start, start :=
        prod_le_prod fun _ hp => (mem_range.mp (hsub hp)).le
      _ ≤ E 4 14000 := by
        rw [prod_const]
        exact pow_step (j:=2) start_le (hc.trans start_le)
  have big (m : ℕ) (hm : 5 ≤ m) : 100000 ≤ E 1 m := by
    rw [E_one]
    exact Nat.pow_le_pow_right (by decide : 0 < 10) hm
  have he := big 14000 (by decide)
  exact (pow_step hW (he.trans (hs (by decide : 1 ≤ 4)))).trans
    (hs (by decide : 6 ≤ 7))

theorem W_le (hn : threshold ≤ N) : (W : ℝ) ≤ (N : ℝ) ^ (0.00001 : ℝ) := by
  have h : (W : ℝ)^100000 ≤ N := by exact_mod_cast W_pow.trans hn
  have hr := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 0.00001)
  rwa [← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    show ((100000:ℕ):ℝ) * 0.00001 = 1 by norm_num, Real.rpow_one] at hr

def pre (N : ℕ) (c : ℝ) := (small N c).filter fun p => p < start

theorem pre_le (N : ℕ) (c : ℝ) : modulus (pre N c) ≤ W := by
  have h : pre N c ⊆ primes start := fun p hp => mem_filter.mpr
    ⟨mem_range.mpr (mem_filter.mp hp).2, is_prime N c p (mem_filter.mp hp).1⟩
  exact prod_le_prod_of_subset_of_one_le h fun _ hp _ => (mem_filter.mp hp).2.one_le

/-- The unit factor covers the empty sieve even for levels below one. -/
theorem coeff_support (hq : coeff up N c D q ≠ 0) :
    (q : ℝ) ≤ max 1 (level N c D) * (modulus (pre N c) : ℝ) := by
  by_cases he : small N c = ∅
  · have hq1 : q = 1 := by
      by_contra h
      apply hq
      unfold coeff lamPreLowerGen lamPreUpperGen
      split_ifs <;> simp [he, riLam, sum_filter, Ne.symm h]
    simpa only [hq1, pre, he, filter_empty, modulus, prod_empty, Nat.cast_one, mul_one]
      using (le_max_left (1 : ℝ) (level N c D))
  have hp (p : ℕ) (h : p ∈ small N c) : (p : ℝ) < level N c D := by
    have hlt := mem_range.mp (mem_filter.mp (mem_filter.mp h).1).1
    have hN : 1 < (N : ℝ) := by exact_mod_cast (is_prime N c p h).one_lt.trans hlt
    refine lt_of_lt_of_le ?_ (le_max_left (z N c) D)
    have hn := zero_lt_one.trans hN
    rw [z, ← Real.log_lt_log_iff (by exact_mod_cast (is_prime N c p h).pos)
      (Real.rpow_pos_of_pos hn c), Real.log_rpow hn]
    exact (div_lt_iff₀ (Real.log_pos hN)).mp (mem_filter.mp h).2.1
  obtain ⟨p, h⟩ := nonempty_iff_ne_empty.mpr he
  have hd : 1 < level N c D :=
    lt_trans (by exact_mod_cast (is_prime N c p h).one_lt) (hp p h)
  have sp := primeSplit_filter (is_prime N c) start
  have pos : ∀ p ∈ pre N c, 1 ≤ p := fun p h => (sp.primeQ p h).one_le
  rw [max_eq_right hd.le, mul_comm, modulus, Nat.cast_prod]
  apply le_of_lt
  unfold coeff at hq
  split at hq
  · obtain ⟨S, hs, T, ht, rfl⟩ := riLam_support hq
    have hs' := mem_powerset.mp hs
    have ht' := mem_powerset.mp (mem_filter.mp ht).1
    exact riLam_upper_prod_lt _ hd hs' pos (sp.disj.mono hs' ht') (mem_filter.mp ht).2
  · unfold lamPreLowerGen at hq
    split at hq
    · obtain ⟨S, hs, T, ht, rfl⟩ := riLam_support hq
      have hs' := mem_powerset.mp hs
      have ht' := mem_powerset.mp (mem_filter.mp ht).1
      exact riLam_lower_prod_lt _ hd hs' pos (sp.disj.mono hs' ht') ht'
        (fun r hr => hp r (mem_filter.mp hr).1) (mem_filter.mp ht).2
    · exact (hq rfl).elim

theorem coeff_support_nat (hq : coeff up N c D q ≠ 0) :
    q ≤ ⌊max 1 (level N c D) * (modulus (pre N c) : ℝ)⌋₊ :=
  Nat.le_floor (coeff_support hq)

theorem coeff_support_D (hD : max 1 (z N c) ≤ D) (hq : coeff up N c D q ≠ 0) :
    q ≤ ⌊D * (modulus (pre N c) : ℝ)⌋₊ := by
  obtain ⟨h₁, hz⟩ := max_le_iff.mp hD
  simpa only [level, max_eq_right hz, max_eq_right h₁] using coeff_support_nat hq

theorem coeff_support_threshold (hn : threshold ≤ N) (hq : coeff up N c D q ≠ 0) :
    q ≤ ⌊max 1 (level N c D) * (N : ℝ) ^ (0.00001 : ℝ)⌋₊ := by
  apply Nat.le_floor
  exact (coeff_support hq).trans (mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr (pre_le N c)).trans (W_le hn)) (zero_le_one.trans (le_max_left _ _)))

theorem coeff_support_pos (hn : threshold ≤ N) (hc : 0 < c)
    (hq : coeff up N c D q ≠ 0) :
    q ≤ ⌊level N c D * (N : ℝ) ^ (0.00001 : ℝ)⌋₊ := by
  have h : 1 ≤ level N c D := ((S10.z_gt_one_iff hn).mpr hc).le.trans (le_max_left _ _)
  simpa only [max_eq_right h] using coeff_support_threshold hn hq

theorem coeff_upper_one (N : ℕ) (c D : ℝ) : coeff true N c D 1 = 1 := by
  simpa [coeff, lamPreUpperGen, sum_filter, GoldbachBelowTwo.Sieve.DPlus_empty] using
    (riLam_divSum (Φ := GoldbachBelowTwo.Sieve.DPlus (level N c D))
      (primeSplit_filter (is_prime N c) start) (n:=1) one_ne_zero)

theorem raw_D_counterexample (N : ℕ) (c : ℝ) :
    coeff true N c 0 1 ≠ 0 ∧ ¬ 1 ≤ ⌊0 * (modulus (pre N c) : ℝ)⌋₊ := by
  simp [coeff_upper_one]

end Article169.T06
