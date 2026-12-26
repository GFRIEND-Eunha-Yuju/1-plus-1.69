import Article169.Separated

/-! Discrete partial summation for the single-residue early sieve. -/
noncomputable section
set_option autoImplicit false
namespace Article169.I15
open Separated Finset Real

variable {N z : ℕ}

/-- Moving the endpoint adds at most one prime, at the new logarithmic height. -/
private theorem step (n : ℕ) :
    (∑ p ∈ (n+1).primesLE, (log p)^2 * Z13.a p) -
      (∑ p ∈ n.primesLE, (log p)^2 * Z13.a p) =
      (Window.B (n+1) - Window.B n) * log (n+1 : ℕ) := by
  have hs := Nat.primesLE_mono (Nat.le_succ n)
  rw [Window.B, Window.B, ← sum_sdiff_eq_sub hs, ← sum_sdiff_eq_sub hs, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h, ho⟩ := mem_sdiff.mp hp
  obtain ⟨hu, hpr⟩ := Nat.mem_primesLE.mp h
  have hl : n < p := lt_of_not_ge fun he => ho (Nat.mem_primesLE.mpr ⟨he, hpr⟩)
  have he : p = n+1 := by omega
  rw [he, Z13.a]
  ring

/-- The loss from the logarithmic mesh telescopes to less than one. -/
private theorem mesh {x : ℝ} (hx : 1 ≤ x) :
    (log (x+1) - log x)^2 / 2 ≤ 1/x - 1/(x+1) := by
  have hp := zero_lt_one.trans_le hx
  have hd := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [log_div (by positivity) hp.ne'] at hd
  have h : log (x+1) - log x ≤ 1/x := by
    rw [add_div, div_self hp.ne'] at hd
    linarith only [hd]
  have hl := sub_nonneg.mpr (log_le_log hp (le_add_of_nonneg_right zero_le_one))
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hl h 2) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  field_simp
  linarith

private theorem abel {n : ℕ} (hn : 1 ≤ n) :
    (∑ p ∈ n.primesLE, (log p)^2 * Z13.a p) ≤
      Window.B n * log n - (log n)^2 / 2 + log n + (1 - 1/(n:ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : Nat.primesLE 1 = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      exact (Nat.prime_of_mem_primesLE hp).one_lt.not_ge (Nat.le_of_mem_primesLE hp)
    simp [h]
  | succ n hn ih =>
    have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hd := log_le_log (zero_lt_one.trans_le hx)
      (show (n : ℝ) ≤ n + 1 by linarith)
    have hb : log n - 1 ≤ Window.B n := Z03.pred_lower hn
    have hs := step n
    rw [Nat.cast_add, Nat.cast_one] at hs ⊢
    linarith only [hs, ih, mesh hx, mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hd)]

/-- The full prime sum already has leading coefficient one half. -/
theorem prime_second (hz : 2 ≤ z) :
    (∑ p ∈ z.primesLE, (log p)^2 * Z13.a p) ≤
      (log z)^2 / 2 + 5.78 * log z + 1 := by
  have hz' : 1 ≤ z := by omega
  have hl := log_nonneg (show (1 : ℝ) ≤ z by exact_mod_cast hz')
  linarith only [abel hz', mul_le_mul_of_nonneg_right (Window.bracket hz).2 hl,
    show (0 : ℝ) ≤ 1 / z by positivity]

private theorem rate_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))

/-- The estimate also holds for an empty cutoff and for arbitrary prime subsets. -/
theorem subset_second {s : Finset ℕ} (hs : s ⊆ primes z) :
    (∑ p ∈ s, (log p)^2 * Z13.a p) ≤ (log z)^2 / 2 + 5.78 * log z + 1 := by
  have sub : s ⊆ z.primesLE := fun p hp => Nat.mem_primesLE.mpr
    ⟨(mem_range.mp (mem_filter.mp (hs hp)).1).le, (mem_filter.mp (hs hp)).2⟩
  rcases s.eq_empty_or_nonempty with he | ⟨p, hp⟩
  · rw [he, sum_empty]
    have hl : 0 ≤ log z := by
      rcases z.eq_zero_or_pos with h | h
      · simp [h]
      exact log_nonneg (by exact_mod_cast (show 1 ≤ z from h))
    positivity
  have hz := (Nat.prime_of_mem_primesLE (sub hp)).two_le.trans (Nat.le_of_mem_primesLE (sub hp))
  exact (sum_le_sum_of_subset_of_nonneg sub fun _ hm _ =>
    mul_nonneg (sq_nonneg _) (rate_nonneg (Nat.prime_of_mem_primesLE hm))).trans (prime_second hz)

theorem variance_le_second {s : Finset ℕ} (hs : s ⊆ primes z) :
    (∑ p ∈ s, (log p)^2 * Z13.a p * (1 - Z13.a p)) ≤ ∑ p ∈ s, (log p)^2 * Z13.a p := by
  refine sum_le_sum fun p hp => ?_
  have ha := rate_nonneg (mem_filter.mp (hs hp)).2
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) ha) (sub_le_self _ ha)

/-- Finite variance estimate for every N, including odd N and small cutoffs. -/
theorem variance_le (N : ℕ) :
    (∑ p ∈ G19.early N, (log p)^2 * Z13.a p * (1 - Z13.a p)) ≤
      (log (Cut.low N))^2 / 2 + 5.78 * log (Cut.low N) + 1 := by
  have h : G19.early N ⊆ primes (Cut.low N) := filter_subset _ _
  exact (variance_le_second h).trans (subset_second h)

private theorem rounding {x y : ℝ} (hx : 8 * 10^238 ≤ x) (hy : 0 ≤ y) (hu : y ≤ x + 1) :
    y^2 / 2 + 5.78 * y + 1 ≤ (1/2 + 1/10^238) * x^2 := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  linarith only [hx, hu, pow_le_pow_left₀ hy hu 2, mul_le_mul_of_nonneg_right hx hx0]

/-- Even before the variance correction, the leading half survives ceiling the cutoff. -/
theorem early_second (hn : threshold ≤ N) :
    (∑ p ∈ G19.early N, (log p)^2 * Z13.a p) ≤
      (1/2 + 1/10^238) * (Sift.ordinary * log N)^2 := by
  have hb : 0.01 ≤ Sift.ordinary := by norm_num [Sift.ordinary]
  obtain ⟨hl, hu⟩ := R51.log_z hn hb
  have hx : 8 * 10^238 ≤ Sift.ordinary * log N := by
    unfold Sift.ordinary
    linarith only [K15.huge hn]
  have h : G19.early N ⊆ primes (Cut.low N) := filter_subset _ _
  exact (subset_second h).trans (rounding hx ((le_trans (by norm_num) hx).trans hl) hu)

/-- Variance on the unrounded logarithmic scale. -/
theorem variance_scaled (hn : threshold ≤ N) :
    (∑ p ∈ G19.early N, (log p)^2 * Z13.a p * (1 - Z13.a p)) ≤
      (1/2 + 1/10^238) * (Sift.ordinary * log N)^2 :=
  (variance_le_second (show G19.early N ⊆ primes (Cut.low N) from filter_subset _ _)).trans
    (early_second hn)

/-- A numerical coefficient on the log N scale for use in the tail estimate. -/
theorem variance_log_N (hn : threshold ≤ N) :
    (∑ p ∈ G19.early N, (log p)^2 * Z13.a p * (1 - Z13.a p)) ≤
      0.003787303 * (log N)^2 := by
  refine (variance_scaled hn).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num [Sift.ordinary]) (sq_nonneg _)

theorem second_at_low (hn : threshold ≤ N) :
    (∑ p ∈ G19.early N, (log p)^2 * Z13.a p) ≤
      (1/2 + 1/10^238) * (log (Cut.low N))^2 := by
  have hl := (R51.log_z hn (show 0.01 ≤ Sift.ordinary by norm_num [Sift.ordinary])).1
  have hx : 0 ≤ Sift.ordinary * log N := by
    unfold Sift.ordinary
    linarith only [Sector.at_tower hn]
  exact (early_second hn).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hl 2) (by positivity))

theorem early_variance (hn : threshold ≤ N) :
    (∑ p ∈ G19.early N, (log p)^2 * Z13.a p * (1 - Z13.a p)) ≤
      (1/2 + 1/10^238) * (log (Cut.low N))^2 :=
  (variance_le_second (show G19.early N ⊆ primes (Cut.low N) from filter_subset _ _)).trans
    (second_at_low hn)

theorem variance_bound (hn : threshold ≤ N) :
    (∑ p ∈ G19.early N, (log p)^2 * Z13.a p * (1 - Z13.a p)) ≤
      0.502 * (log (Cut.low N))^2 :=
  (early_variance hn).trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

end Article169.I15
