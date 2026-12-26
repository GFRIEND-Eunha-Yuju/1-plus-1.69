import Route56.E15

/-! Lower moments for the sixteen half-open prime bands. The logarithms
of the excluded primes are charged only once against the target. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Article169.BG03
open Finset Real
open Range52 (edge)

variable {N : ℕ} {a b : ℝ}

/-- The least allowed cutoff makes every denominator larger than ten logarithms. -/
private theorem cutoff (hn : threshold ≤ N) (ha : 0.01 ≤ a) :
    10 * log N + 1 ≤ (Cut.z N a : ℝ) := by
  have hL := K15.huge hn
  have hl : 0 < log N := by linarith only [hL]
  have he := Real.pow_div_factorial_le_exp _ (show 0 ≤ 0.01 * log N by positivity) 2
  norm_num [Nat.factorial] at he
  have hz : (0 : ℝ) < Cut.z N a := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) (R51.three_le_z hn ha))
  refine le_trans ?_ ((le_log_iff_exp_le hz).mp
    ((mul_le_mul_of_nonneg_right ha hl.le).trans (R51.log_z hn ha).1))
  linarith only [he, hL, mul_le_mul_of_nonneg_right hL hl.le]

/-- The omitted prime divisors contribute at most one tenth before normalization. -/
theorem removed (hn : threshold ≤ N) (ha : 0.01 ≤ a) (b : ℝ) :
    ∑ q ∈ (primes (Cut.z N b) \ primes (Cut.z N a)).filter (fun q => q ∣ N),
      log q / ((q:ℝ)-1) ≤ 1/10 := by
  let s := (primes (Cut.z N b) \ primes (Cut.z N a)).filter (fun q => q ∣ N)
  have hN : 0 < N := zero_lt_one.trans (above hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hs : s ⊆ N.primeFactors := by
    intro q hq
    obtain ⟨hm,hd⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_sdiff.mp hm).1).2,hd,hN.ne'⟩
  calc
    _ ≤ ∑ q ∈ s, log q / (10 * log N) := by
      refine sum_le_sum fun q hq => ?_
      have hp := Nat.prime_of_mem_primeFactors (hs hq)
      have hq0 : Cut.z N a ≤ q := le_of_not_gt fun h =>
        (mem_sdiff.mp (mem_filter.mp hq).1).2 (mem_filter.mpr ⟨mem_range.mpr h,hp⟩)
      exact div_le_div_of_nonneg_left (log_natCast_nonneg q) (by positivity)
        (le_sub_iff_add_le.mpr ((cutoff hn ha).trans (Nat.cast_le.mpr hq0)))
    _ ≤ 1/10 := by
      rw [← sum_div, div_le_iff₀ (by positivity)]
      refine (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => log_natCast_nonneg q)).trans ?_
      linarith only [V09.divisor_logs hN]

/-- Lower bound on any such interval, including the two integer roundings. -/
theorem interval_lower (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    (b-a) * log N - 7 ≤
      ∑ q ∈ (primes (Cut.z N b) \ primes (Cut.z N a)).filter (fun q => ¬ q ∣ N),
        log q / ((q:ℝ)-1) := by
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hz := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hle : Cut.z N a ≤ Cut.z N b :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)
  have hlu : l ≤ u := Nat.sub_le_sub_right hle 1
  have hlo : log l ≤ a * log N := by
    rw [← log_rpow (zero_lt_one.trans hN)]
    exact log_le_log (by exact_mod_cast (show 0 < l by omega))
      (Nat.lt_ceil.mp (show l < Cut.z N a by unfold l; omega)).le
  have hhi : b * log N ≤ log u + 1 := by
    have h : (Cut.z N b : ℝ) ≤ 2 * u := by
      exact_mod_cast (show Cut.z N b ≤ 2 * u by unfold u; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < Cut.z N b by omega)) h
    rw [log_mul (by norm_num) (by exact_mod_cast (show u ≠ 0 by omega))] at hm
    linarith only [hm, (R51.log_z hn (ha.trans hab)).1, log_two_lt_d9]
  have heq : (∑ q ∈ primes (Cut.z N b) \ primes (Cut.z N a), log q / ((q:ℝ)-1)) =
      Window.B u - Window.B l := by
    rw [show primes (Cut.z N b) = u.primesLE from Nat.primesBelow_eq_primesLE_sub_one _,
      show primes (Cut.z N a) = l.primesLE from Nat.primesBelow_eq_primesLE_sub_one _,
      sum_sdiff_eq_sub (Nat.primesLE_mono hlu)]
    rfl
  rw [← sum_filter_add_sum_filter_not _ (fun q => q ∣ N)] at heq
  linarith only [heq, removed hn ha b, hlo, hhi, (Window.bracket hl).2,
    (Window.bracket (hl.trans hlu)).1]

/-- The normalized loss is at most seven divided by the target logarithm. -/
theorem lower_strong (hn : threshold ≤ N) {i : ℕ} (hi : i < 16) :
    edge (i+1) - edge i - 7 / log N ≤
      ∑ q ∈ J12a.band N i, (log q / log N) / ((q:ℝ)-1) := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  rw [BD11.band_eq hn hi]
  simp_rw [div_right_comm (log _) (log N) _]
  rw [← sum_div, le_div_iff₀ hl, sub_mul, div_mul_cancel₀ _ hl.ne']
  exact interval_lower hn (BL09.endpoints hi).1 (BL09.endpoints hi).2

/-- Uniform lower moment of a band after excluding the target's prime factors. -/
theorem lower (hn : threshold ≤ N) {i : ℕ} (hi : i < 16) :
    Range52.edge (i+1) - Range52.edge i - 1/10^10 ≤
      ∑ q ∈ J12a.band N i, (Real.log q / Real.log N) / ((q:ℝ)-1) := by
  refine le_trans (sub_le_sub_left ?_ _) (lower_strong hn hi)
  rw [div_le_iff₀ (by linarith only [K15.huge hn] : 0 < log N)]
  linarith only [K15.huge hn]

end Article169.BG03
