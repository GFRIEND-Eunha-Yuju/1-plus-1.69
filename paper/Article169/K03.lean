import Article169.Z03
import Article169.Credit

/-! An upper bound for the singular series from the odd prime divisors. -/

set_option autoImplicit false
namespace Article169.K03
open Finset Real Moment X02

private theorem odd_spec (N : ℕ) (p : ℕ) (hp : p ∈ divisors N) :
    p.Prime ∧ 2 < p :=
  ⟨divisor_prime hp, (mem_filter.mp hp).2⟩

/-- The local correction cancels the corresponding factor in the finite twin prime product. -/
theorem cn_le_product (N : ℕ) :
    CN N ≤ ∏ p ∈ divisors N, factor p := by
  change C2 * (∏ p ∈ divisors N, ((p : ℝ) - 1) / (p - 2)) ≤ _
  have hn : 0 ≤ ∏ p ∈ divisors N, ((p : ℝ) - 1) / (p - 2) := by
    refine prod_nonneg fun p hp => ?_
    have h : (2 : ℝ) < p := by exact_mod_cast (odd_spec N p hp).2
    exact div_nonneg (by linarith) (by linarith)
  refine (mul_le_mul_of_nonneg_right (finite_ge_c2 _ (odd_spec N)) hn).trans_eq ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h : (2 : ℝ) < p := by exact_mod_cast (odd_spec N p hp).2
  have h0 : 0 < (p : ℝ) := by linarith
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  have h2 : 0 < (p : ℝ) - 2 := by linarith
  have hb : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  rw [factor, inv_eq_one_div, eq_div_iff hb.ne', cFactor]
  field_simp
  ring

/-- Normalize against the squarefree Euler product on the odd prime divisors. -/
theorem cn_mass (N : ℕ) :
    (8039 : ℝ) / 10000 * CN N ≤ mass (divisors N) := by
  have hp : 0 < ∏ p ∈ divisors N, (1 - (p : ℝ)⁻¹) := by
    refine prod_pos fun p h => sub_pos.mpr (inv_lt_one_of_one_lt₀ ?_)
    exact_mod_cast (divisor_prime h).one_lt
  have hc := correction_lower _ (odd_spec N)
  simp only [one_div] at hc
  refine (mul_le_mul_of_nonneg_left (cn_le_product N) (by norm_num : (0 : ℝ) ≤ 8039/10000)).trans ?_
  simp only [factor, prod_inv_distrib]
  exact (mul_inv_le_iff₀ hp).mpr hc

/-- Above the split point, the product of the distinct primes divides N. -/
private theorem divisor_tail {N : ℕ} (hN : 0 < N) {z : ℝ} (hz : 0 < z)
    (s : Finset ℕ) (hs : s ⊆ N.primeFactors) (hl : ∀ p ∈ s, z ≤ p) :
    ∑ p ∈ s, log p / (p + 1) ≤ log N / z := by
  have hp : ∀ p ∈ s, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors (hs h)
  have hd : (∏ p ∈ s, p) ∣ N :=
    (Q10.forall_dvd_iff_prod_dvd s N hp).mp fun _ h => Nat.dvd_of_mem_primeFactors (hs h)
  have hne : ∀ p ∈ s, (p : ℝ) ≠ 0 := fun p h => by exact_mod_cast (hp p h).ne_zero
  calc
    _ ≤ ∑ p ∈ s, log p / z := by
      refine sum_le_sum fun p h => ?_
      exact div_le_div_of_nonneg_left (log_nonneg (by exact_mod_cast (hp p h).one_le))
        hz (by linarith only [hl p h])
    _ ≤ _ := by
      rw [← sum_div, ← log_prod hne, ← Nat.cast_prod]
      exact div_le_div_of_nonneg_right
        (log_le_log (by exact_mod_cast Moment.mp hp) (by exact_mod_cast Nat.le_of_dvd hN hd)) hz.le

/-- Split the odd prime divisors at a real cutoff, including equality in the lower range. -/
theorem divisor_moment {N : ℕ} (hN : 0 < N) {z : ℝ} (hz : 1 ≤ z) :
    ∑ p ∈ divisors N, log p / (p + 1) ≤ log z + log 4 + log N / z := by
  let n := ⌊z⌋₊
  have hn : 1 ≤ n := Nat.floor_pos.mpr hz
  have hz0 := zero_lt_one.trans_le hz
  have hlog : log n ≤ log z := log_le_log (by exact_mod_cast hn) (Nat.floor_le hz0.le)
  have sub : (divisors N).filter (fun p => p ≤ n) ⊆ n.primesLE := by
    intro p hp
    obtain ⟨hd, hle⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle, divisor_prime hd⟩
  have out : (divisors N).filter (fun p => ¬ p ≤ n) ⊆ N.primeFactors :=
    fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  rw [← sum_filter_add_sum_filter_not (divisors N) (fun p => p ≤ n)]
  refine add_le_add ((Moment.first hn _ sub).trans (add_le_add_left hlog _))
    (divisor_tail hN hz0 _ out ?_)
  exact fun _ hp => le_of_not_ge fun h => (mem_filter.mp hp).2 (Nat.le_floor h)

/-- The singular series bound with a free split point. -/
theorem cn_split {N : ℕ} (hN : 0 < N) {z : ℝ} (hz : 1 ≤ z) :
    (8039 : ℝ) / 10000 * CN N ≤ log z + log 4 + log N / z + 2 := by
  have ha : 0 < log z + log 4 + log N / z :=
    add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (log_nonneg hz) (log_pos (by norm_num)))
      (div_nonneg (log_nonneg (by exact_mod_cast hN)) (zero_le_one.trans hz))
  exact (cn_mass N).trans (mass_le _ (fun _ h => divisor_prime h)
    (fun h => lt_irrefl 2 (odd_spec N 2 h).2) _ ha (divisor_moment hN hz))

/-- A square-root saving in the logarithm, with no parity hypothesis on N. -/
theorem cn_sqrt {N : ℕ} (hn : threshold ≤ N) :
    CN N ≤ 100 * Real.sqrt (Real.log N) := by
  have hN : 0 < N := lt_of_lt_of_le (by decide) (above hn)
  have hL : 1 ≤ log N := by linarith only [Sector.at_tower hn]
  have hr : 1 ≤ √(log N) := le_sqrt_of_sq_le (by simpa using hL)
  have hp := zero_lt_one.trans_le hr
  have h := cn_split hN hr
  rw [show log N / √(log N) = √(log N) from
    (div_eq_iff hp.ne').mpr (mul_self_sqrt (zero_le_one.trans hL)).symm] at h
  linarith only [h, hr, log_le_sub_one_of_pos hp,
    log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

end Article169.K03
