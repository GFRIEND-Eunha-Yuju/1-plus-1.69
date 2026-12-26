import Article169.Sharp
import Article169.V02

/-! Explicit logarithmic damping of signed sieve errors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical

namespace Article169.X02
open Finset Real Sift

def factor (p : ℕ) : ℝ := (1 - (p : ℝ)⁻¹)⁻¹

private theorem base_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - (p : ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

theorem factor_ge {p : ℕ} (hp : p.Prime) : 1 ≤ factor p :=
  (one_le_inv₀ (base_pos hp)).mpr (sub_le_self _ (by positivity))

theorem prod_mono {s t : Finset ℕ} (h : s ⊆ t) (ht : ∀ p ∈ t, p.Prime) :
    ∏ p ∈ s, factor p ≤ ∏ p ∈ t, factor p :=
  prod_le_prod_of_subset_of_one_le₀ h (fun p hp ↦ zero_le_one.trans (factor_ge (ht p (h hp))))
    (fun p hp _ ↦ factor_ge (ht p hp))

/-- The Euler product over primes strictly below the endpoint contains the harmonic sum. -/
theorem log_le_euler (k : ℕ) :
    log k ≤ ∏ p ∈ k.primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := by
  cases k with
  | zero => simp
  | succ n =>
    let f : ℕ →* ℝ :=
      { toFun := fun m ↦ (m : ℝ)⁻¹
        map_one' := by simp
        map_mul' := by intros; simp [mul_comm] }
    have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
      intro p hp
      change ‖(p : ℝ)⁻¹‖ < 1
      rw [Real.norm_of_nonneg (by positivity)]
      exact sub_pos.mp (base_pos hp)
    have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      hf (n + 1)).2
    refine (log_add_one_le_harmonic n).trans ?_
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    have hs : ∀ m ∈ Icc 1 n, m ∈ (n + 1).smoothNumbers := fun m hm ↦
      Nat.mem_smoothNumbers_of_lt (mem_Icc.mp hm).1 (Nat.lt_succ_of_le (mem_Icc.mp hm).2)
    rw [← sum_subtype_of_mem (fun m : ℕ ↦ (m : ℝ)⁻¹) hs]
    exact sum_le_hasSum _ (fun m _ ↦ by change 0 ≤ (m.val : ℝ)⁻¹; positivity) h

private theorem prefix_le {q : ℕ} (hq : 2 ≤ q) :
    (8039 : ℝ) / 10000 * (∏ p ∈ q.primesLE, factor p) ≤ 2 * (log q + log 4 + 2) := by
  let s := q.primesLE.erase 2
  have sub : s ⊆ q.primesLE := erase_subset _ _
  have hs : ∀ p ∈ s, p.Prime ∧ 2 < p := by
    intro p hp
    have h := Nat.prime_of_mem_primesLE (sub hp)
    exact ⟨h, lt_of_le_of_ne h.two_le (ne_of_mem_erase hp).symm⟩
  have hl : 0 < log q := log_pos (by exact_mod_cast (show 1 < q from hq))
  have hm := Moment.mass_le s (fun p hp ↦ (hs p hp).1) (notMem_erase _ _)
    (log q + log 4) (add_pos hl (log_pos (by norm_num))) (Moment.first (by omega) s sub)
  have hp : 0 < ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := prod_pos fun p h ↦ base_pos (hs p h).1
  have hc := Moment.correction_lower s hs
  simp only [one_div] at hc
  have hb := (mul_inv_le_iff₀ hp).mpr hc
  have he : ∏ p ∈ q.primesLE, factor p = 2 * (∏ p ∈ s, (1 - (p : ℝ)⁻¹))⁻¹ := by
    rw [← mul_prod_erase _ factor (Nat.mem_primesLE.mpr ⟨hq, Nat.prime_two⟩)]
    simp only [s, factor, prod_inv_distrib]
    norm_num
  rw [he]
  linarith only [hb, hm]

private def front : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

private theorem small_prefix : ∏ p ∈ (128 : ℕ).primesLE, factor p ≤ 881 / 100 := by
  have h : (128 : ℕ).primesLE = front.toFinset := by decide +kernel
  rw [h, List.prod_toFinset factor (show front.Nodup by decide)]
  norm_num [front, factor, List.prod_cons]

private theorem prefix_log {q : ℕ} (hq : 2 ≤ q) :
    ∏ p ∈ q.primesLE, factor p ≤ 106 / 25 * log q := by
  have mono (n : ℕ) (h : q ≤ n) : ∏ p ∈ q.primesLE, factor p ≤ ∏ p ∈ n.primesLE, factor p :=
    prod_mono (Nat.primesLE_mono h) (fun _ hp ↦ Nat.prime_of_mem_primesLE hp)
  have lower (n : ℕ) (h : 2 ^ n ≤ q) : (n : ℝ) * log 2 ≤ log q := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast h)
  rcases eq_or_lt_of_le hq with rfl | h3
  · rw [show (2 : ℕ).primesLE = {2} by decide +kernel]
    norm_num [factor]
    linarith only [log_two_gt_d9]
  by_cases h7 : q ≤ 7
  · have h : log 3 ≤ log q := log_le_log (by norm_num) (by exact_mod_cast h3)
    refine (mono 7 h7).trans ?_
    rw [show (7 : ℕ).primesLE = {2, 3, 5, 7} by decide +kernel]
    norm_num [factor]
    linarith only [h, log_three_gt_d9]
  by_cases h128 : q ≤ 128
  · have h := lower 3 (by norm_num; omega)
    norm_num at h
    exact ((mono 128 h128).trans small_prefix).trans (by linarith only [h, log_two_gt_d9])
  have h := lower 7 (by norm_num; omega)
  norm_num at h
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  linarith only [prefix_le hq, h, h4, log_two_gt_d9]

theorem factor_prod_nonneg {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    0 ≤ ∏ p ∈ s, factor p :=
  prod_nonneg fun p hp ↦ zero_le_one.trans (factor_ge (hs p hp))

theorem cancel_density (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Q11.density s * (∏ p ∈ s, factor p) ≤ 1 := by
  rw [Q11.density, ← prod_mul_distrib]
  have ht (p : ℕ) (hp : p ∈ s) : (2 : ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
  apply prod_le_one₀
  · intro p hp
    exact mul_nonneg (sub_nonneg.mpr (div_le_self zero_le_one (by linarith only [ht p hp])))
      (zero_le_one.trans (factor_ge (hs p hp)))
  intro p hp
  rw [factor, mul_inv_le_iff₀ (base_pos (hs p hp)), one_mul, ← one_div (p : ℝ)]
  exact sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one
    (by linarith only [ht p hp]) (by linarith)) _

def divisors (N : ℕ) := N.primeFactors.filter (2 < ·)

theorem divisor_prime {N p : ℕ} (hp : p ∈ divisors N) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1

theorem divisor_bound (N : ℕ) :
    (65 : ℝ) / 100 * (∏ p ∈ divisors N, factor p) ≤ CN N := by
  refine mul_le_mul P13.c2.le ?_ (factor_prod_nonneg (fun _ hp ↦ divisor_prime hp))
    (le_trans (by norm_num) P13.c2.le)
  refine prod_le_prod₀ (fun p hp ↦ zero_le_one.trans (factor_ge (divisor_prime hp))) ?_
  intro p hp
  have h : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  have hp0 : 0 < (p : ℝ) := by linarith
  rw [factor, inv_eq_one_div, div_le_div_iff₀ (base_pos (divisor_prime hp)) (by linarith)]
  field_simp
  linarith

/-- Split at `q` and restore the omitted odd prime divisors of `N`. -/
private theorem split_product {N q : ℕ} (hn : 1 < N) (hq : 2 ≤ q) :
    Q11.density ((small N ordinary).filter (q < ·)) * (ordinary * log N) ≤
      (∏ p ∈ q.primesLE, factor p) * ∏ p ∈ divisors N, factor p := by
  let k := ⌈exp (ordinary * log N)⌉₊
  let t := (small N ordinary).filter (q < ·)
  have hN : (1 : ℝ) < N := by exact_mod_cast hn
  have hL := log_pos hN
  have ht : ∀ p ∈ t, p.Prime := fun p hp ↦ is_prime N ordinary p (mem_filter.mp hp).1
  have hq' : ∀ p ∈ q.primesLE, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primesLE hp
  have hd : Disjoint (divisors N) t := disjoint_left.mpr fun _ hp hu ↦
    (mem_filter.mp (mem_filter.mp hu).1).2.2 (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)
  have hp : ∀ p ∈ divisors N ∪ t, p.Prime := fun p h ↦
    (mem_union.mp h).elim divisor_prime (ht p)
  have lo : k.primesBelow.filter (· ≤ q) ⊆ q.primesLE := by
    intro p h
    obtain ⟨hm, he⟩ := mem_filter.mp h
    exact Nat.mem_primesLE.mpr ⟨he, Nat.prime_of_mem_primesBelow hm⟩
  have hi : k.primesBelow.filter (fun p ↦ ¬p ≤ q) ⊆ divisors N ∪ t := by
    intro p h
    obtain ⟨hm, he⟩ := mem_filter.mp h
    obtain ⟨hk, hpr⟩ := Nat.mem_primesBelow.mp hm
    apply mem_union.mpr
    by_cases hdiv : p ∣ N
    · exact Or.inl (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdiv, by omega⟩, by omega⟩)
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
    have hlog : log p < ordinary * log N := (log_lt_iff_lt_exp hp0).mpr (Nat.lt_ceil.mp hk)
    have hlt : p < N := by
      have hx := (log_lt_log_iff hp0 (zero_lt_one.trans hN)).mp
        (hlog.trans (by unfold ordinary; linarith only [hL]))
      exact_mod_cast hx
    exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt, hpr⟩,
      (div_lt_iff₀ hL).mpr hlog, hdiv⟩, lt_of_not_ge he⟩)
  have h : ordinary * log N ≤ ∏ p ∈ k.primesBelow, factor p := by
    apply le_trans _ (log_le_euler k)
    simpa only [log_exp] using log_le_log (exp_pos _) (Nat.le_ceil (exp (ordinary * log N)))
  rw [← prod_filter_mul_prod_filter_not k.primesBelow (· ≤ q) factor] at h
  have hu := h.trans (mul_le_mul (prod_mono lo hq') (prod_mono hi hp)
    (factor_prod_nonneg (fun p h ↦ hp p (hi h))) (factor_prod_nonneg hq'))
  rw [prod_union hd, ← mul_assoc] at hu
  have hn0 := mul_nonneg (factor_prod_nonneg hq')
    (factor_prod_nonneg (fun _ h ↦ divisor_prime (N := N) h))
  refine (mul_le_mul_of_nonneg_left hu (Q11.density_nonneg t ht)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right hn0 (cancel_density t ht)

private theorem normalized {N q : ℕ} (hn : 1 < N) (hq : 2 ≤ q) :
    65 / 100 * (Q11.density ((small N ordinary).filter (q < ·)) * (ordinary * log N)) ≤
      (∏ p ∈ q.primesLE, factor p) * CN N := by
  have hc : (0 : ℝ) ≤ 65 / 100 := by norm_num
  refine (mul_le_mul_of_nonneg_left (split_product hn hq) hc).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (divisor_bound N)
    (factor_prod_nonneg (fun _ hp ↦ Nat.prime_of_mem_primesLE hp))

/-- Uniform damping for the strict suffix up to `N ^ (100 / 1149)`. -/
theorem suffix_le {N q : ℕ} (hn : 1 < N) (hq : 2 ≤ q) :
    Q11.density ((small N ordinary).filter (q < ·)) ≤ 75 * CN N * log q / log N := by
  rw [le_div_iff₀ (log_pos (by exact_mod_cast hn))]
  have hc : 0 ≤ CN N := le_trans (by norm_num) (Sector.cn N).le
  have hl : 0 ≤ log q := log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have h := normalized hn hq
  unfold ordinary at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_right (prefix_log hq) hc, mul_nonneg hc hl]

/-- Keeping the additive constant improves the leading coefficient for large `q`. -/
theorem suffix_le_shifted {N q : ℕ} (hn : 1 < N) (hq : 2 ≤ q) :
    Q11.density ((small N ordinary).filter (q < ·)) ≤
      44 * CN N * (log q + log 4 + 2) / log N := by
  rw [le_div_iff₀ (log_pos (by exact_mod_cast hn))]
  have hc : 0 ≤ CN N := le_trans (by norm_num) (Sector.cn N).le
  have hl : 0 ≤ log q := log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have ht : 0 ≤ log q + log 4 + 2 := by
    have := log_pos (by norm_num : (1 : ℝ) < 4)
    positivity
  have h := normalized hn hq
  unfold ordinary at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_right (prefix_le hq) hc, mul_nonneg hc ht]

/-- The logarithmic moment of the positive excess losses. -/
def positiveMoment (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ q ∈ small N ordinary, max (V02.localError N (small N ordinary) w q) 0 * log q

/-- Control even the sum restricted to positive errors, without using cancellation. -/
theorem positive_error_le {N : ℕ} (hn : 1 < N) (w : ℕ → ℝ) :
    (∑ q ∈ small N ordinary, max (V02.localError N (small N ordinary) w q) 0 *
      Q11.density ((small N ordinary).filter (q < ·))) ≤
      75 * CN N / log N * positiveMoment N w := by
  rw [positiveMoment, mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  have h := suffix_le hn (is_prime N ordinary q hq).two_le
  refine (mul_le_mul_of_nonneg_left h (le_max_right _ _)).trans_eq ?_
  ring

/-- Negative local errors can only increase the surviving signed mass. -/
theorem error_le {N : ℕ} (hn : 1 < N) (w : ℕ → ℝ) :
    (∑ q ∈ small N ordinary, V02.localError N (small N ordinary) w q *
      Q11.density ((small N ordinary).filter (q < ·))) ≤
      75 * CN N / log N * positiveMoment N w := by
  refine le_trans (sum_le_sum fun q _ ↦ ?_) (positive_error_le hn w)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Q11.density_nonneg _
    (fun p hp ↦ is_prime N ordinary p (mem_filter.mp hp).1))

theorem sumAP_lower {N : ℕ} (hn : 1 < N) (w : ℕ → ℝ) :
    (∑ p ∈ pool N, w p) * Q11.density (small N ordinary) -
      75 * CN N / log N * positiveMoment N w ≤ sumAP N (small N ordinary) w := by
  rw [V02.sumAP_eq _ _ _ (is_prime N ordinary)]
  exact sub_le_sub_left (error_le hn w) _

theorem pooled_of_positiveMoment {N : ℕ} (hn : 1 < N) {er : ℝ}
    (h : 75 * CN N / log N * positiveMoment N (Joint.combined N) ≤
      (∑ p ∈ pool N, Joint.combined N p) * Q11.density (small N ordinary) -
        (R - 18 * er) * H N) :
    Joint.Pooled N er :=
  (V02.pooled_iff N er).mpr ((error_le hn (Joint.combined N)).trans h)

end Article169.X02
