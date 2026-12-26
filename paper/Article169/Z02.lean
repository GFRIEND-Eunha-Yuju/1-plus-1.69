import Article169.Credit

/-! Amplified upper bounds for the prefix Euler product and the strict sieve suffix. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.Z02
open Finset Real Sift

/-- The elementary mass bound covers the range below the amplification threshold. -/
private theorem odd_mass (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (ho : 2 ∉ s)
    (a : ℝ) (ha : 0 < a) (h : ∑ p ∈ s, log p / (p + 1) ≤ a) :
    123 / 100 * Moment.mass s ≤ a + 400 := by
  rcases le_total 1000 a with he | he
  · exact Dilate.amplified s hs ho a he h
  linarith only [he, Moment.mass_le s hs ho a ha h]

/-- Retain the exact product of the amplification and squarefree correction constants. -/
theorem prefix_amplified {q : ℕ} (hq : 2 ≤ q) :
    988797 / 1000000 * (∏ p ∈ q.primesLE, X02.factor p) ≤
      2 * (log q + log 4 + 400) := by
  let s := q.primesLE.erase 2
  have sub : s ⊆ q.primesLE := erase_subset _ _
  have hs : ∀ p ∈ s, p.Prime ∧ 2 < p := by
    intro p hp
    have h := Nat.prime_of_mem_primesLE (sub hp)
    exact ⟨h, lt_of_le_of_ne h.two_le (ne_of_mem_erase hp).symm⟩
  have hl : 0 < log q := log_pos (by exact_mod_cast (show 1 < q from hq))
  have hm := odd_mass s (fun p hp ↦ (hs p hp).1) (notMem_erase _ _) (log q + log 4)
    (add_pos hl (log_pos (by norm_num))) (Moment.first (by omega) s sub)
  have hp : 0 < ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
    refine prod_pos fun p h ↦ sub_pos.mpr (inv_lt_one_of_one_lt₀ ?_)
    exact_mod_cast (hs p h).1.one_lt
  have hc := Moment.correction_lower s hs
  simp only [one_div] at hc
  have hb := (mul_inv_le_iff₀ hp).mpr hc
  have he : ∏ p ∈ q.primesLE, X02.factor p = 2 * (∏ p ∈ s, (1 - (p : ℝ)⁻¹))⁻¹ := by
    rw [← mul_prod_erase _ X02.factor (Nat.mem_primesLE.mpr ⟨hq, Nat.prime_two⟩)]
    simp only [s, X02.factor, prod_inv_distrib]
    norm_num
  rw [he]
  linarith only [hm, hb]

/-- An affine bound for every integer endpoint, including the prime 2. -/
theorem prefix_le {q : ℕ} (hq : 2 ≤ q) :
    ∏ p ∈ q.primesLE, X02.factor p ≤ 2.03 * log q + 1000 := by
  have hq0 : 0 < log q := log_pos (by exact_mod_cast (show 1 < q from hq))
  linarith only [prefix_amplified hq, hq0, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

/-- Split the harmonic product at `q` for any upper cut at most `N`.
The ceiling keeps the upper endpoint strict even when it is integral. -/
theorem split_product {N q : ℕ} {c : ℝ} (hn : 1 < N) (hq : 2 ≤ q) (hc : c ≤ 1) :
    Q11.density ((small N c).filter (q < ·)) * (c * log N) ≤
      (∏ p ∈ q.primesLE, X02.factor p) * ∏ p ∈ X02.divisors N, X02.factor p := by
  let k := ⌈exp (c * log N)⌉₊
  let t := (small N c).filter (q < ·)
  have hN : (1 : ℝ) < N := by exact_mod_cast hn
  have hL := log_pos hN
  have ht : ∀ p ∈ t, p.Prime := fun p hp ↦ is_prime N c p (mem_filter.mp hp).1
  have hp : ∀ p ∈ q.primesLE, p.Prime := fun _ h ↦ Nat.prime_of_mem_primesLE h
  have hd : Disjoint (X02.divisors N) t := disjoint_left.mpr fun _ h hu ↦
    (mem_filter.mp (mem_filter.mp hu).1).2.2 (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1)
  have hu : ∀ p ∈ X02.divisors N ∪ t, p.Prime := fun p h ↦
    (mem_union.mp h).elim X02.divisor_prime (ht p)
  have lo : k.primesBelow.filter (· ≤ q) ⊆ q.primesLE := by
    intro p h
    obtain ⟨hm, he⟩ := mem_filter.mp h
    exact Nat.mem_primesLE.mpr ⟨he, Nat.prime_of_mem_primesBelow hm⟩
  have hi : k.primesBelow.filter (fun p ↦ ¬p ≤ q) ⊆ X02.divisors N ∪ t := by
    intro p h
    obtain ⟨hm, he⟩ := mem_filter.mp h
    obtain ⟨hk, hpr⟩ := Nat.mem_primesBelow.mp hm
    apply mem_union.mpr
    by_cases hdiv : p ∣ N
    · exact Or.inl (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdiv, by omega⟩, by omega⟩)
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
    have hlog : log p < c * log N := (log_lt_iff_lt_exp hp0).mpr (Nat.lt_ceil.mp hk)
    have hlt : p < N := by
      have h' := (log_lt_log_iff hp0 (zero_lt_one.trans hN)).mp
        (hlog.trans_le (mul_le_of_le_one_left hL.le hc))
      exact_mod_cast h'
    exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt, hpr⟩,
      (div_lt_iff₀ hL).mpr hlog, hdiv⟩, lt_of_not_ge he⟩)
  have h : c * log N ≤ ∏ p ∈ k.primesBelow, X02.factor p := by
    apply le_trans _ (X02.log_le_euler k)
    simpa only [log_exp] using log_le_log (exp_pos _) (Nat.le_ceil (exp (c * log N)))
  rw [← prod_filter_mul_prod_filter_not k.primesBelow (· ≤ q) X02.factor] at h
  have hsplit := h.trans (mul_le_mul (X02.prod_mono lo hp) (X02.prod_mono hi hu)
    (X02.factor_prod_nonneg (fun p h ↦ hu p (hi h))) (X02.factor_prod_nonneg hp))
  rw [prod_union hd, ← mul_assoc] at hsplit
  have hn0 := mul_nonneg (X02.factor_prod_nonneg hp)
    (X02.factor_prod_nonneg (fun _ h ↦ X02.divisor_prime (N := N) h))
  refine (mul_le_mul_of_nonneg_left hsplit (Q11.density_nonneg t ht)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right hn0 (X02.cancel_density t ht)

/-- Keep the slope exact before specializing the sieve exponent. -/
theorem suffix_scaled {N q : ℕ} {c : ℝ} (hn : 1 < N) (hq : 2 ≤ q) (hc : c ≤ 1) :
    (65 / 100) * (988797 / 1000000) *
        (Q11.density ((small N c).filter (q < ·)) * (c * log N)) ≤
      2 * CN N * (log q + log 4 + 400) := by
  have hq0 := X02.factor_prod_nonneg (s := q.primesLE)
    (fun _ h ↦ Nat.prime_of_mem_primesLE h)
  have hN : 0 ≤ CN N := le_trans (by norm_num) (Sector.cn N).le
  linarith only [split_product hn hq hc, mul_le_mul_of_nonneg_left (X02.divisor_bound N) hq0,
    mul_le_mul_of_nonneg_right (prefix_amplified hq) hN]

/-- For the ordinary sieve the logarithmic coefficient is below 35.755. -/
theorem suffix_le_shifted {N q : ℕ} (hn : 1 < N) (hq : 2 ≤ q) :
    Q11.density ((small N ordinary).filter (q < ·)) ≤
      35.755 * CN N * (log q + log 4 + 400) / log N := by
  rw [le_div_iff₀ (log_pos (by exact_mod_cast hn))]
  have hN : 0 ≤ CN N := le_trans (by norm_num) (Sector.cn N).le
  have hl : 0 < log q := log_pos (by exact_mod_cast (show 1 < q from hq))
  have h4 : 0 < log 4 := log_pos (by norm_num)
  have h := suffix_scaled hn hq (show ordinary ≤ 1 by norm_num [ordinary])
  unfold ordinary at h ⊢
  linarith only [h, mul_nonneg hN (by positivity : 0 ≤ log q + log 4 + 400)]

/-- Keep both earlier estimates for small primes and cap the density at one. -/
def suffixBound (N q : ℕ) : ℝ :=
  min (75 * CN N * log q / log N)
    (min (44 * CN N * (log q + log 4 + 2) / log N)
      (min (35.755 * CN N * (log q + log 4 + 400) / log N) 1))

theorem suffix_le {N q : ℕ} (hn : 1 < N) (hq : 2 ≤ q) :
    Q11.density ((small N ordinary).filter (q < ·)) ≤ suffixBound N q := by
  refine le_min (X02.suffix_le hn hq) (le_min (X02.suffix_le_shifted hn hq)
    (le_min (suffix_le_shifted hn hq) ?_))
  have hp (p : ℕ) (h : p ∈ (small N ordinary).filter (q < ·)) : (2 : ℝ) ≤ p := by
    exact_mod_cast (is_prime N ordinary p (mem_filter.mp h).1).two_le
  apply prod_le_one₀
  · intro p h
    exact sub_nonneg.mpr (div_le_self zero_le_one (by linarith only [hp p h]))
  intro p h
  exact sub_le_self _ (div_nonneg zero_le_one (by linarith only [hp p h]))

/-- Only positive errors use the upper bound. Negative errors retain their lower weight. -/
def envelope (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ q ∈ small N ordinary, max (V02.localError N (small N ordinary) w q) 0 * suffixBound N q) -
    (36923 / 10000) / log N * Credit.negativeMoment N w

theorem envelope_le_credit (N : ℕ) (w : ℕ → ℝ) : envelope N w ≤ Credit.envelope N w := by
  unfold envelope Credit.envelope
  apply sub_le_sub_right
  rw [X02.positiveMoment, mul_sum]
  refine sum_le_sum fun q _ ↦ ?_
  unfold suffixBound
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (le_max_right _ _)).trans_eq ?_
  ring

theorem signed_error {N : ℕ} (hn : threshold ≤ N) (he : Even N) (w : ℕ → ℝ) :
    (∑ q ∈ small N ordinary, V02.localError N (small N ordinary) w q *
      Q11.density ((small N ordinary).filter (q < ·))) ≤ envelope N w := by
  rw [envelope, Credit.negativeMoment, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  let x := V02.localError N (small N ordinary) w q
  have hu := mul_le_mul_of_nonneg_left (suffix_le (above hn) (is_prime _ _ _ hq).two_le)
    (le_max_right x 0)
  have hl := mul_le_mul_of_nonneg_left (Credit.suffix_lower hn he hq) (le_max_right (-x) 0)
  refine le_trans ?_ ((sub_le_sub hu hl).trans_eq ?_)
  · rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  · dsimp [x]
    ring

/-- The original debit is unchanged. -/
def bound (N : ℕ) : ℝ := 18 * envelope N (fun _ ↦ 1) + Credit.debit N

theorem bound_le_credit (N : ℕ) : bound N ≤ Credit.bound N := by
  unfold bound Credit.bound
  linarith only [envelope_le_credit N (fun _ ↦ 1)]

theorem deficit_le {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    Moment.deficit N ≤ bound N := by
  have h := signed_error hn he (fun _ ↦ 1)
  have hv := V02.sumAP_eq N (small N ordinary) (fun _ ↦ 1) (is_prime N ordinary)
  rw [sum_const, nsmul_eq_mul, mul_one, euler N ordinary _ (pool N).card] at hv
  rw [bound, Credit.debit_eq, Moment.deficit, Moment.discrepancy_eq]
  linarith only [h, hv]

/-- A sufficient signed error budget for the pooled sieve. -/
theorem pooled {N : ℕ} (hn : threshold ≤ N) (he : Even N) {er : ℝ}
    (h : bound N ≤ (940555 / 10000 + 18 * er) * H N) : Joint.Pooled N er :=
  Dilate.pooled_of_deficit hn he ((deficit_le hn he).trans h)

end Article169.Z02
