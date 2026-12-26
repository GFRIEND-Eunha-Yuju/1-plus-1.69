import Article169.Band
import Article169.F18

/-! Reciprocal mass and tariff of the late prime interval. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Classical
namespace Article169.G10
open Finset Real Thin Tables

variable {N : ℕ}

/-- The finite product bounds the exponential of the negative reciprocal sum. -/
private theorem product_le (q n : ℕ) :
    Window.V q n ≤ exp (-(∑ p ∈ n.primesLE \ q.primesLE, 1 / ((p : ℝ)-1))) := by
  rw [Window.V, Q11.density, ← sum_neg_distrib, exp_sum]
  refine prod_le_prod₀ ?_ ?_
  · intro p hp
    have h : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1).two_le
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ) < p-1)).mpr (by linarith))
  · intro p _
    simpa only [sub_eq_add_neg, add_comm] using add_one_le_exp (-(1 / ((p : ℝ)-1)))

/-- Uniform prefix estimate. Both endpoints are strict prime cutoffs. -/
theorem prefix_lt (hn : threshold ≤ N) {b C : ℝ} (hb : Sift.ordinary ≤ b)
    (hc : b < 0.0870322 * exp C) :
    (∑ p ∈ primes (Cut.z N b) \ primes (Cut.low N), 1 / ((p : ℝ)-1)) < C := by
  let q := Cut.low N - 1
  let n := Cut.z N b - 1
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hL := Sector.at_tower hn
  have hl := log_pos hN
  have hz : 3 ≤ Cut.low N := R51.three_le_z hn (by norm_num [Sift.ordinary])
  have hq : 2 ≤ q := by unfold q; omega
  have he : Cut.low N ≤ Cut.z N b :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hb)
  have hqn : q ≤ n := Nat.sub_le_sub_right he 1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlow : 0.0870322 * log N < log q - 5.78 := by
    have h : (Cut.low N : ℝ) ≤ 2*q := by
      exact_mod_cast (show Cut.low N ≤ 2*q by unfold q; omega)
    have hm := log_le_log (show (0:ℝ) < Cut.low N by exact_mod_cast (show 0 < Cut.low N by omega)) h
    rw [log_mul (by norm_num) hq0.ne'] at hm
    have hr := (R51.log_z hn (show 0.01 ≤ Sift.ordinary by norm_num [Sift.ordinary])).1
    unfold Cut.low at hm
    unfold Sift.ordinary at hr hm
    linarith only [hr, hm, log_two_lt_d9, hL]
  have hhigh : log n ≤ b * log N := by
    have h : (n : ℝ) < (N : ℝ)^b :=
      Nat.lt_ceil.mp (show n < Cut.z N b by unfold n; omega)
    rw [← log_rpow (zero_lt_one.trans hN)]
    exact log_le_log (by exact_mod_cast (show 0 < n by omega)) h.le
  have hv : 0.0870322 < Window.V q n * b := by
    apply lt_of_mul_lt_mul_right _ hl.le
    rw [mul_assoc]
    exact (hlow.trans_le (Window.comparison hq hqn).1).trans_le
      (mul_le_mul_of_nonneg_left hhigh (Window.V_nonneg q n))
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num [Sift.ordinary]) hb
  have hh := hv.trans_le (mul_le_mul_of_nonneg_right (product_le q n) hb0.le)
  rw [exp_neg, inv_mul_eq_div, lt_div_iff₀ (exp_pos _)] at hh
  have h := exp_lt_exp.mp (lt_of_mul_lt_mul_left (hh.trans hc) (by norm_num))
  rw [show primes (Cut.z N b) = n.primesLE from Nat.primesBelow_eq_primesLE_sub_one _,
    show primes (Cut.low N) = q.primesLE from Nat.primesBelow_eq_primesLE_sub_one _]
  exact h

theorem late_mass_lt (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, 1 / ((q : ℝ)-1)) < 1.21901 := by
  apply prefix_lt hn (by norm_num [Sift.ordinary] : Sift.ordinary ≤ 0.2945)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (sum_le_exp_of_nonneg (by norm_num) 9) (by norm_num))
  norm_num [sum_range_succ, Nat.factorial]


/-- The mass below edge i, restricted to the late interval. -/
def below (N i : ℕ) :=
  ∑ q ∈ latePrimes N, (if level N q < i then (1:ℝ) else 0) * (1 / ((q : ℝ)-1))

private theorem below_lt (hn : threshold ≤ N) (i : ℕ) (hi : i ≤ 24) (b : ℚ)
    (hedge : ∀ j ∈ range i, edges.getD (j+1) 0 ≤ b)
    (hb : Sift.ordinary ≤ (b : ℝ)) {C : ℝ} (hc : (b : ℝ) < 0.0870322 * exp C) :
    below N i < C := by
  simp only [below, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine lt_of_le_of_lt ?_ (prefix_lt hn hb hc)
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨h, hl⟩ := mem_filter.mp hq
    have hp := (F18.mem_late.mp h).1
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, hp⟩, (mem_sdiff.mp h).2⟩
    have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    rw [Cut.z, Nat.lt_ceil, ← log_lt_log_iff (by exact_mod_cast hp.pos : (0 : ℝ) < q)
      (rpow_pos_of_pos h0 _), log_rpow h0, ← div_lt_iff₀ (log_pos hN)]
    by_contra! hge
    refine hl.not_ge ((card_range i).symm.le.trans (card_le_card ?_))
    intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hj).trans_le hi),
      ((Rat.cast_le (K := ℝ)).mpr (hedge j hj)).trans hge⟩
  · intro q hq _
    have hp := (mem_filter.mp (mem_sdiff.mp hq).1).2
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))

private theorem steps (i : ℕ) (hi : i < 16) :
    max 9 (V20.debit i) = 9 +
      0.7924529 * (if i < 1 then 1 else 0) +
      0.7924528 * (if i < 2 then 1 else 0) +
      1.0754717 * (if i < 3 then 1 else 0) +
      0.3962264 * (if i < 4 then 1 else 0) +
      0.7924528 * (if i < 5 then 1 else 0) +
      0.7924529 * (if i < 6 then 1 else 0) +
      0.490566 * (if i < 7 then 1 else 0) +
      0.4150943 * (if i < 8 then 1 else 0) +
      0.2830189 * (if i < 10 then 1 else 0) := by
  interval_cases i <;> norm_num [V20.debit, V20.debits, List.getD]

/-- The floor of nine leaves exactly nine downward jumps in the late tariff. -/
theorem tariff_eq (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, Band.tariff N q / ((q : ℝ)-1)) =
      9 * (∑ q ∈ latePrimes N, 1 / ((q : ℝ)-1)) +
      0.7924529 * below N 1 + 0.7924528 * below N 2 + 1.0754717 * below N 3 +
      0.3962264 * below N 4 + 0.7924528 * below N 5 + 0.7924529 * below N 6 +
      0.490566 * below N 7 + 0.4150943 * below N 8 + 0.2830189 * below N 10 := by
  simp only [below, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hp, hlo, hhi⟩ := F18.mem_late.mp hq
  rw [Band.tariff, ite_eq_right hlo.not_gt, steps _ ((F18.low_iff (above hn) hp).mpr hhi)]
  ring


private theorem certificate (hn : threshold ≤ N) (i : ℕ) (hi : i ≤ 24) (b : ℚ)
    (hedge : ∀ j ∈ range i, edges.getD (j+1) 0 ≤ b)
    (hb : Sift.ordinary ≤ (b : ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (hc : (b : ℝ) < 0.0870322 * ∑ j ∈ range 9, C^j / (j.factorial : ℝ)) :
    below N i < C :=
  below_lt hn i hi b hedge hb (hc.trans_le
    (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hC 9) (by norm_num)))

/-- Charge each tariff jump only on its own prefix of the late interval. -/
theorem tariff_lt (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, Band.tariff N q / ((q : ℝ)-1)) < 13.93085 := by
  have h1 : below N 1 < 0.18769 := by
    apply certificate hn 1 (by decide) (21/200) (by decide +kernel) (by norm_num [Sift.ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h2 : below N 2 < 0.31704 := by
    apply certificate hn 2 (by decide) (239/2000) (by decide +kernel) (by norm_num [Sift.ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h3 : below N 3 < 0.43529 := by
    apply certificate hn 3 (by decide) (269/2000) (by decide +kernel) (by norm_num [Sift.ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h4 : below N 4 < 0.49482 := by
    apply certificate hn 4 (by decide) (571/4000) (by decide +kernel) (by norm_num [Sift.ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h5 : below N 5 < 0.55596 := by
    apply certificate hn 5 (by decide) (607/4000) (by decide +kernel) (by norm_num [Sift.ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h6 : below N 6 < 0.65022 := by
    apply certificate hn 6 (by decide) (667/4000) (by decide +kernel) (by norm_num [Sift.ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h7 : below N 7 < 0.7473 := by
    apply certificate hn 7 (by decide) (147/800) (by decide +kernel) (by norm_num [Sift.ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h8 : below N 8 < 0.80833 := by
    apply certificate hn 8 (by decide) (25/128) (by decide +kernel) (by norm_num [Sift.ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h10 : below N 10 < 0.83952 := by
    apply certificate hn 10 (by decide) (403/2000) (by decide +kernel) (by norm_num [Sift.ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  rw [tariff_eq hn]
  linarith only [late_mass_lt hn, h1, h2, h3, h4, h5, h6, h7, h8, h10]

/-- The saving persists after removing any ineligible late primes. -/
theorem tariff_gap (hn : threshold ≤ N) {s : Finset ℕ} (hs : s ⊆ latePrimes N) :
    4.06915 < 18 - ∑ q ∈ s, Band.tariff N q / ((q : ℝ)-1) := by
  have h : (∑ q ∈ s, Band.tariff N q / ((q : ℝ)-1)) < 13.93085 := by
    refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hs ?_) (tariff_lt hn)
    intro q hq _
    obtain ⟨hp, hlo, _⟩ := F18.mem_late.mp hq
    rw [Band.tariff, ite_eq_right hlo.not_gt]
    exact div_nonneg ((show (0 : ℝ) ≤ 9 by norm_num).trans (le_max_left _ _))
      (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  linarith only [h]

end Article169.G10
