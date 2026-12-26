import Route54.T09

/-! The modulus-one discrepancy retains the full prefix saving from BV. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped Classical
namespace Article169.Ux09
open Finset Real Filter F20 Chebyshev Kernel53 T09
variable {N n : ℕ}

private theorem delta_pos (N i : ℕ) : 0 ≤ delta N i := by
  have hp : (1:ℝ) < (max 2 (i+1) : ℕ) := by exact_mod_cast (show 1 < max 2 (i+1) by omega)
  apply sub_nonneg.mpr
  split
  · simp only [kernel, ← one_div]
    exact one_div_le_one_div_of_le (log_pos hp)
      (log_le_log (zero_lt_one.trans hp) (by exact_mod_cast (show max 2 (i+1) ≤ max 2 (i+1+1) by omega)))
  · exact inv_nonneg.mpr (log_pos hp).le

private theorem delta_mass (N : ℕ) : ∑ i ∈ range (N-2), delta N i ≤ 2 := by
  let f (i : ℕ) := if i < N-2 then kernel i else 0
  have h : (∑ i ∈ range (N-2), delta N i) = -(f (N-2) - f 0) := by
    rw [← sum_range_sub, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp only [delta, f, ite_eq_left (mem_range.mp hi), neg_sub]
  rw [h]
  simp only [f, lt_self_iff_false, ↓reduceIte, zero_sub, neg_neg]
  split
  · norm_num [kernel, ← one_div, div_le_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)]
    linarith only [log_two_gt_d9]
  · norm_num

private theorem shift (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range n, f (i+1) = ∑ p ∈ Icc 1 n, f p := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_Icc_succ_top (by omega : 1 ≤ n+1)]

private theorem removed (hn : 1 < N) (hy : n ≤ N-2) (q : ℕ) :
    |thetaAP n q N - ∑ i ∈ range n, term N q (i+1)| ≤ log N := by
  let s := (Icc 1 n).filter fun p => p ≡ N [MOD q] ∧ p.Prime
  let t := (Icc 1 n).filter fun p => p ∈ Sift.pool N ∧ p ≡ N [MOD q]
  have sub : t ⊆ s := by
    intro p hp
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨ha,hc,(mem_filter.mp (mem_filter.mp hb).1).2⟩
  rw [thetaAP, Nat.floor_natCast, shift]
  unfold term
  rw [← sum_filter, ← sum_sdiff_eq_sub sub]
  have he : s \ t ⊆ N.primeFactors.filter (fun p => p ≤ N-2 ∧ p ≡ N [MOD q]) := by
    intro p hp
    obtain ⟨hm,ho⟩ := mem_sdiff.mp hp
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp hm
    have hl := (mem_Icc.mp ha).2.trans hy
    refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hc,?_,by omega⟩,hl,hb⟩
    exact by_contra fun hd => ho (mem_filter.mpr ⟨ha,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hc⟩,by omega,hd⟩,hb⟩)
  have ht := (H02.thetaAP_sub_logAP hn q).2
  rw [H02.thetaAP_sub_logAP_eq hn] at ht
  have pos : ∀ p ∈ N.primeFactors.filter (fun p => p ≤ N-2 ∧ p ≡ N [MOD q]), 0 ≤ log p :=
    fun _ hp => log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_le)
  rw [abs_of_nonneg (sum_nonneg fun p hp => pos p (he hp))]
  exact (sum_le_sum_of_subset_of_nonneg he (fun p hp _ => pos p hp)).trans ht

/-- The logarithmic multiplier is absorbed before removing the prime powers. -/
private theorem powers (hn : threshold ≤ N) :
    (1 + log N)^8 * (psi N - theta N + log N) ≤ Sector.tiny N := by
  have h := Sector.at_tower hn
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hl := log_pos hN
  have hs : 1 ≤ √(N:ℝ) := le_sqrt_of_sq_le (by simpa using hN.le)
  have hu : psi N - theta N + log N ≤ 3 * √(N:ℝ) * log N := by
    linarith only [psi_sub_theta_le hN.le, mul_le_mul_of_nonneg_right hs hl.le]
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (1 + log N)^8)).trans ?_
  unfold Sector.tiny
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) hl.ne',
    log_mul (by norm_num) (by positivity), log_sqrt hp.le, log_div hp.ne' (by positivity), log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [h, Sector.log_cut h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
    log_le_log hl (show log N ≤ 1 + log N by linarith)]

/-- Taking just the first modulus avoids the divisor moment loss. -/
theorem prefix_one (hn : threshold ≤ N) (hb : PrefixBV N) (hy : n ≤ N-2) :
    (1 + log N)^8 * |T09.E N n 1| ≤ 2 * Sector.tiny N := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hl := log_pos hN
  have h1 : 1 ∈ Wider51.slice N := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_rfl, Nat.floor_pos.mpr (one_le_rpow hN.le (by norm_num))⟩,
      Nat.coprime_one_left _⟩
  have herr : |err N n 1| ≤ (N:ℝ) / (1+log N)^135 :=
    (single_le_sum (f := fun q => |err N n q|) (fun _ _ => abs_nonneg _) h1).trans (hb n hy)
  have hx : |T09.E N n 1| ≤ |err N n 1| + (psi N - theta N + log N) := by
    rw [T09.E, abs_sub_comm]
    refine (abs_sub_le _ (psiAP n 1 N) _).trans (add_le_add (abs_sub_comm _ _).le ?_)
    have hy' : (n:ℝ) ≤ N := Nat.cast_le.mpr (hy.trans (Nat.sub_le N 2))
    exact (abs_sub_le _ (thetaAP n 1 N) _).trans
      (add_le_add (powers_le hy' 1 N) (removed (above hn) hy 1))
  refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (1+log N)^8)).trans ?_
  rw [mul_add, two_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_left herr (by positivity)).trans ?_) (powers hn)
  rw [Sector.tiny, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm _ (N:ℝ), mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + log N)
    (by decide : 8+12 ≤ 135)) (Nat.cast_nonneg N)

/-- The unit modulus admits eight extra logarithms, with no parity restriction. -/
theorem realAP_one_pow8 : ∀ᶠ N : ℕ in atTop,
    (1 + log N)^8 * |Kernel53.realAP N 1 - T09.X N| ≤ H N / 10^70 := by
  filter_upwards [prefix_bv, eventually_ge_atTop threshold] with N hb hn
  have h := T09.abel N 1
  rw [Nat.totient_one, Nat.cast_one, div_one] at h
  have ht : 0 ≤ Sector.tiny N := by unfold Sector.tiny; positivity
  rw [h]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity :
    0 ≤ (1 + log N)^8)).trans ?_
  calc
    _ ≤ 2 * Sector.tiny N * ∑ i ∈ range (N-2), delta N i := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_of_nonneg (delta_pos N i), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (prefix_one hn hb (mem_range.mp hi)) (delta_pos N i)
    _ ≤ 2 * Sector.tiny N * 2 := mul_le_mul_of_nonneg_left (delta_mass N) (by positivity)
    _ ≤ _ := by linarith only [Sector.tiny_bound hn, P13.hpos (above hn)]

theorem realAP_one_pow4 : ∀ᶠ N : ℕ in atTop,
    (1 + log N)^4 * |Kernel53.realAP N 1 - T09.X N| ≤ H N / 10^70 := by
  filter_upwards [realAP_one_pow8, eventually_ge_atTop threshold] with N h hn
  have hl : 1 ≤ 1 + log N := by linarith only [Sector.at_tower hn]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by decide : 4 ≤ 8))
    (abs_nonneg _)).trans h

end Article169.Ux09
