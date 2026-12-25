import Article169.Pricing

/-! Strict support and prime interval bounds for the off-diagonal count. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Article169.U15
open OffDiagonal

theorem q_lt {N r q : ℕ} (hq : 0 < q) (hb : (q : ℝ) ^ b170 < r)
    (hp : r * q < N) : (q : ℝ) < (N : ℝ) ^ ((500000 : ℝ) / 849999) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hr := (Real.rpow_pos_of_pos hq' b170).trans hb
  have hm : (r : ℝ) * q < N := by exact_mod_cast hp
  have hn := (mul_pos hr hq').trans hm
  have h₁ := Real.log_lt_log (Real.rpow_pos_of_pos hq' b170) hb
  have h₂ := Real.log_lt_log (mul_pos hr hq') hm
  rw [Real.log_rpow hq', b170] at h₁
  rw [Real.log_mul hr.ne' hq'.ne'] at h₂
  apply (Real.log_lt_log_iff hq' (Real.rpow_pos_of_pos hn _)).mp
  rw [Real.log_rpow hn]
  linarith only [h₁, h₂]

theorem r_sq_lt {N r q : ℕ} (h : q ∈ Q16.Q N r) : r ^ 2 < N := by
  obtain ⟨_, hlt, hp, _⟩ := Finset.mem_filter.mp h
  rw [sq]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left r hlt.le) hp

theorem r_lt_sqrt {N r q : ℕ} (h : q ∈ Q16.Q N r) : (r : ℝ) < Real.sqrt N := by
  apply Real.lt_sqrt_of_sq_lt
  exact_mod_cast r_sq_lt h

/-- Inclusive upper endpoint for a row or a block with lower endpoint d. -/
def cap (N d : ℕ) : ℕ :=
  min ((N - 1) / d) (⌈(N : ℝ) ^ ((500000 : ℝ) / 849999)⌉₊ - 1)

theorem Q_subset {N r d : ℕ} (hd : 0 < d) (hdr : d ≤ r) :
    Q16.Q N r ⊆ (cap N d).primesLE \ d.primesLE := by
  intro q h
  obtain ⟨hq, hlt, hp, _, hb⟩ := Finset.mem_filter.mp h
  have prime : q.Prime := (Finset.mem_filter.mp hq).2
  have hcut := Nat.lt_ceil.mpr (q_lt prime.pos hb hp)
  have hmul := (Nat.mul_le_mul_right q hdr).trans_lt hp
  refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le_min ?_ (by omega), prime⟩,
    fun hm => (hdr.trans_lt hlt).not_ge (Nat.le_of_mem_primesLE hm)⟩
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [Nat.mul_comm]
  omega

theorem Q_card_le_pi {N r d : ℕ} (hd : 0 < d) (hdr : d ≤ r) :
    (Q16.Q N r).card ≤ (cap N d).primeCounting - d.primeCounting := by
  apply (Finset.card_le_card (Q_subset (N := N) hd hdr)).trans
  rcases le_total d (cap N d) with h | h
  · rw [Finset.card_sdiff_of_subset (Nat.primesLE_mono h),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  · rw [Finset.sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono h)]
    exact Nat.zero_le _

def rows (N : ℕ) := (outer N).filter fun r => r ^ 2 < N

theorem count_eq (N : ℕ) :
    count N = ∑ r ∈ rows N, (Q16.Q N r).card := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro r hr h
  exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun _ hq =>
    h (Finset.mem_filter.mpr ⟨hr, r_sq_lt hq⟩))

theorem row_prime {N r : ℕ} (h : r ∈ rows N) : r.Prime :=
  Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1

theorem count_le_pi (N : ℕ) :
    count N ≤ ∑ r ∈ rows N, ((cap N r).primeCounting - r.primeCounting) := by
  rw [count_eq]
  exact Finset.sum_le_sum fun _ h => Q_card_le_pi (row_prime h).pos le_rfl

/-- Chebyshev's estimate applied only to primes at least d. -/
theorem prime_card_log {s : Finset ℕ} {u d : ℕ} (hd : 0 < d)
    (h : s ⊆ u.primesLE) (hl : ∀ p ∈ s, d ≤ p) :
    (s.card : ℝ) * Real.log d ≤ Real.log 4 * u := by
  calc
    _ = ∑ _p ∈ s, Real.log d := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ s, Real.log p := Finset.sum_le_sum fun p hp =>
      Real.log_le_log (by positivity) (by exact_mod_cast hl p hp)
    _ ≤ ∑ p ∈ u.primesLE, Real.log p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg h fun p hp _ => ?_
      exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le)
    _ ≤ _ := by
      rw [← Chebyshev.theta_eq_sum_primesLE_log]
      exact Chebyshev.theta_le_log4_mul_x (by positivity)

theorem Q_card_log {N d r : ℕ} (hd : 0 < d) (hdr : d ≤ r) :
    ((Q16.Q N r).card : ℝ) * Real.log d ≤ Real.log 4 * (cap N d : ℝ) := by
  apply prime_card_log hd
  · exact fun _ h => (Finset.mem_sdiff.mp (Q_subset hd hdr h)).1
  · exact fun _ h => hdr.trans (Finset.mem_filter.mp h).2.1.le

theorem cap_mul_le {N d : ℕ} (hd : 0 < d) :
    (cap N d : ℝ) * d ≤ ((N - 1 : ℕ) : ℝ) := by
  exact_mod_cast (Nat.le_div_iff_mul_le hd).mp
    (show cap N d ≤ (N - 1) / d from min_le_left _ _)

theorem Q_harmonic {N d r : ℕ} (hd : 1 < d) (hdr : d ≤ r) :
    ((Q16.Q N r).card : ℝ) ≤
      Real.log 4 * ((N - 1 : ℕ) : ℝ) / (d * Real.log d) := by
  have hp : 0 < d := by omega
  have hl := Real.log_pos (show (1 : ℝ) < d by exact_mod_cast hd)
  apply (le_div_iff₀ (by positivity : 0 < (d : ℝ) * Real.log d)).mpr
  rw [mul_comm (d : ℝ), ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (Q_card_log hp hdr) (Nat.cast_nonneg d)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (cap_mul_le hp) (Real.log_nonneg (by norm_num))

theorem count_le_harmonic (N : ℕ) :
    (count N : ℝ) ≤ Real.log 4 * ((N - 1 : ℕ) : ℝ) *
      ∑ r ∈ rows N, 1 / (r * Real.log r) := by
  rw [count_eq, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [← mul_div_assoc, mul_one]
  exact Q_harmonic (row_prime hr).one_lt le_rfl

def indices (N : ℕ) := (rows N).image (Nat.log 2)
def block (N k : ℕ) := (rows N).filter fun r => Nat.log 2 r = k

theorem count_blocks (N : ℕ) :
    count N = ∑ k ∈ indices N, ∑ r ∈ block N k, (Q16.Q N r).card := by
  rw [count_eq]
  exact (Finset.sum_fiberwise_of_maps_to (g := Nat.log 2)
    (fun _ h => Finset.mem_image_of_mem _ h) _).symm

theorem block_lower {N k r : ℕ} (h : r ∈ block N k) : 2 ^ k ≤ r := by
  obtain ⟨hr, hk⟩ := Finset.mem_filter.mp h
  rw [← hk]
  exact Nat.pow_log_le_self 2 (row_prime hr).ne_zero

theorem index_pos {N k : ℕ} (h : k ∈ indices N) : 0 < k := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
  exact Nat.log_pos (by decide) (row_prime hr).two_le

theorem count_le_dyadic_pi (N : ℕ) :
    count N ≤ ∑ k ∈ indices N, (block N k).card *
      ((cap N (2 ^ k)).primeCounting - Nat.primeCounting (2 ^ k)) := by
  rw [count_blocks]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun _ hr => Q_card_le_pi (by positivity) (block_lower hr)

theorem block_card_log (N k : ℕ) :
    ((block N k).card : ℝ) * Real.log ((2 : ℝ) ^ k) ≤
      Real.log 4 * 2 ^ (k + 1) := by
  have hs : block N k ⊆ Nat.primesLE (2 ^ (k + 1)) := by
    intro r h
    obtain ⟨hr, hk⟩ := Finset.mem_filter.mp h
    rw [← hk]
    exact Nat.mem_primesLE.mpr ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le,
      row_prime hr⟩
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    prime_card_log (d := 2 ^ k) (by positivity) hs (fun _ h => block_lower h)

theorem block_bound {N k : ℕ} (hk : 0 < k) :
    ((∑ r ∈ block N k, (Q16.Q N r).card : ℕ) : ℝ) ≤
      8 * ((N - 1 : ℕ) : ℝ) / (k : ℝ) ^ 2 := by
  have hd : 1 < (2 : ℕ) ^ k := one_lt_pow₀ (by decide) hk.ne'
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hp : 0 < Real.log ((2 : ℝ) ^ k) := Real.log_pos (by exact_mod_cast hd)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _r ∈ block N k, Real.log 4 * ((N - 1 : ℕ) : ℝ) /
          (((2 : ℕ) ^ k : ℕ) * Real.log (Nat.cast ((2 : ℕ) ^ k) : ℝ)) :=
      Finset.sum_le_sum fun _ hr => Q_harmonic (N := N) hd (block_lower hr)
    _ = ((block N k).card : ℝ) * (Real.log 4 * ((N - 1 : ℕ) : ℝ) /
          ((2 : ℝ) ^ k * Real.log ((2 : ℝ) ^ k))) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (Real.log 4 * 2 ^ (k + 1) / Real.log ((2 : ℝ) ^ k)) *
          (Real.log 4 * ((N - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ k * Real.log ((2 : ℝ) ^ k))) :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mpr (block_card_log N k))
        (div_nonneg (mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity)) (by positivity))
    _ = _ := by
      rw [h4, Real.log_pow, pow_succ]
      field_simp
      ring

theorem count_le_dyadic (N : ℕ) :
    (count N : ℝ) ≤ ∑ k ∈ indices N, 8 * ((N - 1 : ℕ) : ℝ) / (k : ℝ) ^ 2 := by
  rw [count_blocks, Nat.cast_sum]
  exact Finset.sum_le_sum fun _ hk => block_bound (index_pos hk)

/-- A range depending only on N, including truncated boundary blocks. -/
def band (N : ℕ) : Finset ℕ := (Finset.Icc 1 (Nat.log 2 N)).filter fun k : ℕ =>
  0.41175 * Real.log N < ((k : ℝ) + 1) * Real.log 2 ∧
    2 * k * Real.log 2 < Real.log N

theorem indices_subset (N : ℕ) : indices N ⊆ band N := by
  intro k hk
  have hk' := index_pos hk
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
  have hp := (row_prime hr).pos
  have hpr : 0 < (r : ℝ) := by exact_mod_cast hp
  obtain ⟨ho, hs⟩ := Finset.mem_filter.mp hr
  obtain ⟨hrN, hlo⟩ := Finset.mem_filter.mp ho
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨hk', Nat.log_mono_right (Nat.lt_of_mem_primesBelow hrN).le⟩, ?_, ?_⟩
  · have h : (r : ℝ) < (2 : ℝ) ^ (Nat.log 2 r + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
    have t := Real.log_lt_log hpr h
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at t
    exact hlo.trans t
  · have h : (2 : ℝ) ^ Nat.log 2 r ≤ r := by exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
    have t := Real.log_le_log (by positivity) h
    have u := Real.log_lt_log (pow_pos hpr 2) (show (r : ℝ) ^ 2 < N by exact_mod_cast hs)
    rw [Real.log_pow] at t
    rw [Real.log_pow, Nat.cast_ofNat] at u
    linarith only [t, u]

theorem count_le_band (N : ℕ) :
    (count N : ℝ) ≤ ∑ k ∈ band N, 8 * ((N - 1 : ℕ) : ℝ) / (k : ℝ) ^ 2 :=
  (count_le_dyadic N).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (indices_subset N) fun _ _ _ => by positivity)

/-- Keep the sharper of the prime interval and Chebyshev bounds in each block. -/
def cost (N k : ℕ) : ℝ :=
  min (((block N k).card *
    ((cap N (2 ^ k)).primeCounting - Nat.primeCounting (2 ^ k)) : ℕ) : ℝ)
    (8 * ((N - 1 : ℕ) : ℝ) / (k : ℝ) ^ 2)

theorem count_le_cost (N : ℕ) :
    (count N : ℝ) ≤ ∑ k ∈ indices N, cost N k := by
  rw [count_blocks, Nat.cast_sum]
  refine Finset.sum_le_sum fun k hk => le_min ?_ (block_bound (index_pos hk))
  apply Nat.cast_le.mpr
  rw [← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun _ hr => Q_card_le_pi (by positivity) (block_lower hr)

/-- Sufficient numerical comparison only. The bounds discard primality of N - r*q. -/
theorem upper_of_cost {N : ℕ} {e : ℝ}
    (h : ∑ k ∈ indices N, cost N k ≤
      (Pricing.adjusted * Real.log (500000 / 349999) + e) * H N) :
    Pricing.Upper N e :=
  (count_le_cost N).trans h

end Article169.U15
