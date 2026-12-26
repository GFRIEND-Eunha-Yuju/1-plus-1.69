import Article169.Stops

/-! Unsupported ordinary moduli and the cost of taking absolute values. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Article169.V09
open Sift Finset Real

private theorem theta_bound {L : ℝ} (hL : 10^16 ≤ L) :
    3 * L < Chebyshev.theta (8 * L) ∧ log (8 * L) < ordinary * L := by
  let x := 8 * L
  have hx : 10^16 ≤ x := by unfold x; linarith
  have hx1 : 1 ≤ x := by linarith
  have hs : 10^8 ≤ √x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have he := Real.pow_div_factorial_le_exp (√x / 16) (by positivity) 3
  norm_num [Nat.factorial] at he
  have hsq := Real.sq_sqrt (show 0 ≤ x by linarith)
  have hlog : log (x + 2) < √x / 16 := by
    apply (log_lt_iff_lt_exp (by linarith)).mpr
    linarith only [he, hsq, hx, mul_le_mul_of_nonneg_right hs (sq_nonneg (√x))]
  have hlog' := (log_lt_log (show 0 < x by linarith) (show x < x + 2 by linarith)).trans hlog
  have hroot : √x ≤ x / 8 := by
    linarith only [hsq, hs, mul_le_mul_of_nonneg_right hs (sqrt_nonneg x)]
  have hm := mul_le_mul_of_nonneg_left (show (2 : ℝ) / 3 ≤ log 2 by
    linarith only [log_two_gt_d9]) (sub_nonneg.mpr hx1)
  have hb := mul_le_mul_of_nonneg_left hlog'.le (sqrt_nonneg x)
  have hth := Chebyshev.theta_ge' hx1
  change 3 * L < Chebyshev.theta x ∧ log x < ordinary * L
  have hxl : x = 8 * L := rfl
  unfold ordinary
  constructor <;> linarith only [hth, hm, hb, hlog, hlog', hroot, hsq, hx, hxl]

/-- Each distinct prime divisor is charged at most once. -/
theorem divisor_logs {N : ℕ} (hN : 0 < N) :
    ∑ p ∈ N.primeFactors, log p ≤ log N := by
  have hp : ∀ p ∈ N.primeFactors, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors h
  have hne : ∀ p ∈ N.primeFactors, (p : ℝ) ≠ 0 := fun p h => by exact_mod_cast (hp p h).ne_zero
  rw [← log_prod hne, ← Nat.cast_prod]
  exact log_le_log (by exact_mod_cast Moment.mp hp)
    (by exact_mod_cast Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))

/-- Even the primes up to eight times the logarithm suffice. -/
def core (N : ℕ) := (small N ordinary).filter fun q : ℕ => (q : ℝ) ≤ 8 * log N

theorem core_logs {N : ℕ} (hn : threshold ≤ N) :
    2 * log N < ∑ q ∈ core N, log q := by
  have hN := above hn
  have hl : 0 < log N := log_pos (by exact_mod_cast (show 1 < N from hN))
  obtain ⟨ht, hb⟩ := theta_bound (Sector.at_tower hn)
  rw [Chebyshev.theta_eq_sum_primesLE] at ht
  let s := Nat.primesLE ⌊8 * log N⌋₊
  have hsub : s.filter (fun q => ¬ q ∣ N) ⊆ core N := by
    intro q hq
    obtain ⟨hp, hd⟩ := mem_filter.mp hq
    obtain ⟨h, hpr⟩ := Nat.mem_primesLE.mp hp
    have hq' : (q : ℝ) ≤ 8 * log N := (Nat.le_floor_iff (by positivity)).mp h
    have hpos : 0 < (q : ℝ) := by exact_mod_cast hpr.pos
    have hlog := (log_le_log hpos hq').trans_lt hb
    have hlt : q < N := by
      apply Nat.cast_lt (α := ℝ) |>.mp
      apply (log_lt_log_iff hpos (by exact_mod_cast (show 0 < N by omega))).mp
      unfold ordinary at hlog
      linarith only [hlog, hl]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt, hpr⟩,
      (div_lt_iff₀ hl).mpr hlog, hd⟩, hq'⟩
  have hdvd : s.filter (fun q => q ∣ N) ⊆ N.primeFactors := by
    intro q hq
    obtain ⟨hp, hd⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp, hd, by omega⟩
  have h₁ : (∑ q ∈ s with q ∣ N, log q) ≤ log N :=
    (sum_le_sum_of_subset_of_nonneg hdvd fun _ h _ =>
      log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_le)).trans
        (divisor_logs (by omega))
  have h₂ : (∑ q ∈ s with ¬ q ∣ N, log q) ≤ ∑ q ∈ core N, log q :=
    sum_le_sum_of_subset_of_nonneg hsub fun q h _ =>
      log_nonneg (by exact_mod_cast (is_prime _ _ q (mem_filter.mp h).1).one_le)
  rw [← sum_filter_add_sum_filter_not s (fun q => q ∣ N)] at ht
  linarith only [h₁, h₂, ht]

theorem core_large {N : ℕ} (hn : threshold ≤ N) : N ^ 2 < modulus (core N) := by
  have hp : ∀ p ∈ core N, Nat.Prime p := fun p h => is_prime _ _ p (mem_filter.mp h).1
  have hne : ∀ p ∈ core N, (p : ℝ) ≠ 0 := fun p h => by exact_mod_cast (hp p h).ne_zero
  have hN : 0 < N := lt_of_lt_of_le (by decide) (above hn)
  have h := core_logs hn
  rw [← log_prod hne, ← Nat.cast_prod] at h
  apply Nat.cast_lt (α := ℝ) |>.mp
  apply (log_lt_log_iff (by positivity) (by exact_mod_cast Moment.mp hp)).mp
  rw [Nat.cast_pow, log_pow, Nat.cast_ofNat]
  exact h

theorem ordinary_large {N : ℕ} (hn : threshold ≤ N) : N < modulus (small N ordinary) := by
  have hN := above hn
  have hd : modulus (core N) ∣ modulus (small N ordinary) :=
    prod_dvd_prod_of_subset _ _ (fun p => p) (filter_subset _ _)
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) N).trans_lt
    ((core_large hn).trans_le (Nat.le_of_dvd (Moment.mp (is_prime N ordinary)) hd))

theorem ordinary_unsupported {N : ℕ} (hn : threshold ≤ N) :
    small N ordinary ∈ U10.unsupported N (small N ordinary) :=
  mem_filter.mpr ⟨mem_powerset_self _, U10.no_hit ((Nat.sub_le N 2).trans_lt (ordinary_large hn))⟩

theorem ordinary_cost {N : ℕ} (hn : threshold ≤ N) (w : ℕ → ℝ) {M : ℝ} (hM : 0 < M) :
    0 < U10.cost N w M (small N ordinary) ∧
      U10.cost N w M (small N ordinary) ≤ ∑ t ∈ (small N ordinary).powerset, U10.cost N w M t := by
  have h := U10.large_term hM (Subset.refl _) (ordinary_large hn) w
  rwa [U10.cost_of_no_hit w M (mem_filter.mp (ordinary_unsupported hn)).2, abs_of_pos hM]

/-- A minimal subset crossing N overshoots by at most one small prime. -/
theorem crossing {N : ℕ} (hn : threshold ≤ N) :
    ∃ t ∈ (small N ordinary).powerset, N < modulus t ∧ (modulus t : ℝ) ≤ N * (8 * log N) := by
  let T := (core N).powerset.filter fun t => N < modulus t
  have hfull : core N ∈ T := mem_filter.mpr ⟨mem_powerset_self _,
    (Nat.le_self_pow (by decide : 2 ≠ 0) N).trans_lt (core_large hn)⟩
  obtain ⟨t, ht, hmin⟩ := T.exists_min_image card ⟨_, hfull⟩
  obtain ⟨hsub, hd⟩ := mem_filter.mp ht
  have hs := mem_powerset.mp hsub
  refine ⟨t, mem_powerset.mpr (hs.trans (filter_subset _ _)), hd, ?_⟩
  have hN := above hn
  have ht0 : t ≠ ∅ := by
    rintro rfl
    simp [modulus] at hd
    omega
  obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr ht0
  have he : modulus (t.erase q) ≤ N := by
    by_contra! hh
    exact (card_erase_lt_of_mem hq).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset q t).trans hs), hh⟩))
  have eq : modulus (t.erase q) * q = modulus t := prod_erase_mul t (fun p => p) hq
  rw [← eq, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.mpr he) (mem_filter.mp (hs hq)).2
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem two_terms {N : ℕ} (hn : threshold ≤ N) (f : Finset ℕ → ℝ)
    (hf : ∀ t, 0 ≤ f t) (c : ℝ) (hc : 0 ≤ c)
    (he : ∀ t, N < modulus t → f t = c / Nat.totient (modulus t)) :
    f ∅ + c / (N * (8 * log N)) ≤ ∑ t ∈ (small N ordinary).powerset, f t := by
  obtain ⟨t, ht, hd, hb⟩ := crossing hn
  have hN := above hn
  have ht0 : t ≠ ∅ := by
    rintro rfl
    simp [modulus] at hd
    omega
  have hp := Nat.totient_pos.mpr (Nat.zero_le N |>.trans_lt hd)
  have h₀ : (∅ : Finset ℕ) ∈ (small N ordinary).powerset := mem_powerset.mpr (empty_subset _)
  rw [← add_sum_erase _ f h₀]
  refine add_le_add le_rfl (le_trans ?_ (single_le_sum (f := f) (fun u _ => hf u)
    (mem_erase.mpr ⟨ht0, ht⟩)))
  rw [he t hd]
  exact div_le_div_of_nonneg_left hc (by positivity)
    ((Nat.cast_le.mpr (Nat.totient_le _)).trans hb)

/-- The model pays for its modulus-one mismatch and an unsupported class simultaneously. -/
theorem aggregate_cost {N : ℕ} (hn : threshold ≤ N) (w : ℕ → ℝ) (M : ℝ) :
    |ap N w 1 - M| + |M| / (N * (8 * log N)) ≤
      ∑ t ∈ (small N ordinary).powerset, U10.cost N w M t := by
  have h := two_terms hn (U10.cost N w M) (fun _ => abs_nonneg _) |M| (abs_nonneg _)
    (fun _ hd => U10.cost_of_no_hit w M (U10.no_hit ((Nat.sub_le N 2).trans_lt hd)))
  simpa only [U10.cost, modulus, prod_empty, Nat.totient_one, Nat.cast_one, div_one] using h

/-- The same two disjoint terms give a lower bound for the full second moment. -/
theorem aggregate_energy {N : ℕ} (hn : threshold ≤ N) (w : ℕ → ℝ) (M : ℝ) :
    (ap N w 1 - M)^2 + M^2 / (N * (8 * log N)) ≤
      U12.energy (small N ordinary).powerset N w M := by
  let f := fun t => (Nat.totient (modulus t) : ℝ) * U12.discrepancy N w M (modulus t)^2
  have he : ∀ t, N < modulus t → f t = M^2 / Nat.totient (modulus t) := by
    intro t hd
    have hp := Nat.totient_pos.mpr (Nat.zero_le N |>.trans_lt hd)
    have hz : ap N w (modulus t) = 0 := sum_eq_zero fun p h =>
      ite_eq_right (U10.no_hit ((Nat.sub_le N 2).trans_lt hd) p h)
    simp only [f, U12.discrepancy, hz, zero_sub, neg_sq]
    field_simp
  have h := two_terms hn f (fun _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) _
    (sq_nonneg M) he
  simpa only [U12.energy, f, U12.discrepancy, modulus, prod_empty, Nat.totient_one,
    Nat.cast_one, div_one, one_mul] using h

private theorem pool_floor {N : ℕ} (hn : threshold ≤ N) :
    1 / (16 * (log N)^2) < ((pool N).card : ℝ) / (N * (8 * log N)) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have hb : (1/2 : ℝ) * N / log N < (pool N).card :=
    lt_trans (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (show (1/2 : ℝ) < log 2 by linarith only [log_two_gt_d9]) hp) hl)
      (U05.pool_lower_log_two hn).2
  convert div_lt_div_of_pos_right hb (show 0 < (N : ℝ) * (8 * log N) by positivity) using 1
  field_simp
  ring

/-- Calibration at modulus one for the unit weight. -/
theorem calibrated {N : ℕ} (hn : threshold ≤ N) :
    let M := ap N (fun _ => 1) 1
    1 / (16 * (log N)^2) < ∑ t ∈ (small N ordinary).powerset, U10.cost N (fun _ => 1) M t := by
  intro M
  have hm : M = ((pool N).card : ℝ) := by simp [M, ap, Nat.ModEq, Nat.mod_one]
  refine (pool_floor hn).trans_le (le_trans ?_ (aggregate_cost hn (fun _ => 1) M))
  rw [hm, Nat.abs_cast]
  exact le_add_of_nonneg_left (abs_nonneg _)

/-- The principal pool model pays the entire net correction plus the empty-class cost. -/
theorem joint_mismatch {N : ℕ} (hn : threshold ≤ N) :
    |∑ p ∈ pool N, U04.correction N p| + 9 / (8 * (log N)^2) <
      ∑ t ∈ (small N ordinary).powerset,
        U10.cost N (Joint.combined N) (18 * (pool N).card) t := by
  have he : ap N (Joint.combined N) 1 - 18 * (pool N).card = ∑ p ∈ pool N, U04.correction N p := by
    simp only [ap, Nat.ModEq, Nat.mod_one, ↓reduceIte, U04.combined_eq, sum_add_distrib,
      sum_const, nsmul_eq_mul]
    ring
  refine lt_of_lt_of_le ?_ (aggregate_cost hn (Joint.combined N) (18 * (pool N).card))
  rw [he, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 18 * (pool N).card)]
  refine add_lt_add_right ?_ _
  convert mul_lt_mul_of_pos_left (pool_floor hn) (by norm_num : (0 : ℝ) < 18) using 1 <;> ring

/-- The signed summand in the pooled remainder. -/
def summand (N : ℕ) (w : ℕ → ℝ) (M : ℝ) (t : Finset ℕ) :=
  (-1 : ℝ)^t.card * U12.discrepancy N w M (modulus t)

/-- Removing one prime leaves a second empty class with opposite inclusion-exclusion sign. -/
theorem mixed_sign {N : ℕ} (hn : threshold ≤ N) (w : ℕ → ℝ) {M : ℝ} (hM : 0 < M) :
    (∃ t ∈ U10.unsupported N (small N ordinary), summand N w M t < 0) ∧
    (∃ t ∈ U10.unsupported N (small N ordinary), 0 < summand N w M t) := by
  have hd := core_large hn
  have hN := above hn
  have hbig := (Nat.le_self_pow (by decide : 2 ≠ 0) N).trans_lt hd
  have hne : core N ≠ ∅ := by
    intro he
    rw [he] at hbig
    simp [modulus] at hbig
    omega
  obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr hne
  let u := (core N).erase q
  have hqN := mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  have hu : N < modulus u := by
    by_contra! h
    have eq : modulus u * q = modulus (core N) := prod_erase_mul _ (fun p => p) hq
    rw [sq, ← eq] at hd
    exact hd.not_ge (Nat.mul_le_mul h hqN.le)
  have aux (t : Finset ℕ) (hs : t ⊆ core N) (ht : N < modulus t) :
      t ∈ U10.unsupported N (small N ordinary) ∧ U12.discrepancy N w M (modulus t) < 0 := by
    have hh := U10.no_hit ((Nat.sub_le N 2).trans_lt ht)
    have hp := Nat.totient_pos.mpr (Nat.zero_le N |>.trans_lt ht)
    have hz : ap N w (modulus t) = 0 := sum_eq_zero fun p h => ite_eq_right (hh p h)
    refine ⟨mem_filter.mpr ⟨mem_powerset.mpr (hs.trans (filter_subset _ _)), hh⟩, ?_⟩
    rw [U12.discrepancy, hz, sub_neg]
    positivity
  obtain ⟨hu', hdu⟩ := aux u (erase_subset _ _) hu
  obtain ⟨hc, hdc⟩ := aux (core N) (Subset.refl _) hbig
  have he : u.card + 1 = (core N).card := card_erase_add_one hq
  rcases neg_one_pow_eq_or ℝ u.card with h | h
  · exact ⟨⟨u, hu', by simpa only [summand, h, one_mul] using hdu⟩,
      ⟨core N, hc, by simpa only [summand, ← he, pow_succ, h, one_mul, neg_one_mul,
        neg_pos] using hdc⟩⟩
  · exact ⟨⟨core N, hc, by simpa only [summand, ← he, pow_succ, h, neg_mul_neg,
        one_mul] using hdc⟩, ⟨u, hu', by simpa only [summand, h, neg_one_mul, neg_pos] using hdu⟩⟩

/-- The full absolute sum strictly overestimates the magnitude of the signed error. -/
theorem strict_cancellation {N : ℕ} (hn : threshold ≤ N) (w : ℕ → ℝ) {M : ℝ} (hM : 0 < M) :
    |remainder N (small N ordinary) w M| <
      ∑ t ∈ (small N ordinary).powerset, U10.cost N w M t := by
  obtain ⟨⟨s, hs, hneg⟩, ⟨t, ht, hpos⟩⟩ := mixed_sign hn w hM
  let f := summand N w M
  have hcost (u : Finset ℕ) : U10.cost N w M u = |f u| := by
    simp [f, summand, abs_mul, abs_pow, U10.cost, U12.discrepancy]
  simp_rw [hcost]
  change |∑ u ∈ (small N ordinary).powerset, f u| < _
  rw [abs_lt]
  constructor
  · rw [← neg_lt_neg_iff, neg_neg, ← sum_neg_distrib]
    exact sum_lt_sum (fun u _ => neg_le_abs (f u))
      ⟨t, (mem_filter.mp ht).1, by rw [abs_of_pos hpos]; exact neg_lt_self hpos⟩
  · exact sum_lt_sum (fun u _ => le_abs_self (f u))
      ⟨s, (mem_filter.mp hs).1, by rw [abs_of_neg hneg]; linarith only [hneg]⟩

/-- In particular, equality in the full Cauchy budget is impossible for positive mass. -/
theorem strict_energy {N : ℕ} (hn : threshold ≤ N) (w : ℕ → ℝ) {M : ℝ} (hM : 0 < M) :
    remainder N (small N ordinary) w M ^ 2 <
      U12.energy (small N ordinary).powerset N w M *
        ∏ p ∈ small N ordinary, (1 + 1 / ((p : ℝ) - 1)) := by
  rw [← U12.sum_inv_totient _ (is_prime N ordinary), ← sq_abs]
  exact (pow_lt_pow_left₀ (strict_cancellation hn w hM) (abs_nonneg _) (by decide : 2 ≠ 0)).trans_le
    (U12.total_cauchy _ modulus N w M)

end Article169.V09
