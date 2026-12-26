import Article169.Separated

/-! Logarithmic first moment of the late tariff by its nine jumps. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped Classical
namespace Article169.I12
open Separated Finset Real Thin Tables
variable {N : ℕ}

/-- The logarithmic kernel of a prefix is a difference of two Mertens sums. -/
theorem prefix_le (hn : threshold ≤ N) {b : ℝ} (hb : Sift.ordinary ≤ b) :
    (∑ p ∈ primes (Cut.z N b) \ primes (Cut.low N), log p / ((p : ℝ)-1) / log N) ≤
      b - Sift.ordinary + 1/10^14 := by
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
  have hlow : Sift.ordinary * log N ≤ log q + log 2 := by
    have h : (Cut.low N : ℝ) ≤ 2*q := by
      exact_mod_cast (show Cut.low N ≤ 2*q by unfold q; omega)
    have hm := log_le_log (show (0:ℝ) < Cut.low N by exact_mod_cast (show 0 < Cut.low N by omega)) h
    rw [log_mul (by norm_num) hq0.ne', add_comm] at hm
    exact (R51.log_z hn (show 0.01 ≤ Sift.ordinary by norm_num [Sift.ordinary])).1.trans hm
  have hhigh : log n ≤ b * log N := by
    have h : (n : ℝ) < (N : ℝ)^b :=
      Nat.lt_ceil.mp (show n < Cut.z N b by unfold n; omega)
    rw [← log_rpow (zero_lt_one.trans hN)]
    exact log_le_log (by exact_mod_cast (show 0 < n by omega)) h.le
  rw [show primes (Cut.z N b) = n.primesLE from Nat.primesBelow_eq_primesLE_sub_one _,
    show primes (Cut.low N) = q.primesLE from Nat.primesBelow_eq_primesLE_sub_one _]
  rw [← sum_div, sum_sdiff_eq_sub (Nat.primesLE_mono hqn), div_le_iff₀ hl]
  change Window.B n - Window.B q ≤ _
  linarith only [hhigh,hlow,(Window.bracket hq).1,(Window.bracket (hq.trans hqn)).2,
    log_two_lt_d9,hL]

private def below (N i : ℕ) :=
  ∑ q ∈ latePrimes N, (if level N q < i then (1:ℝ) else 0) * (log q / ((q:ℝ)-1) / log N)

private theorem below_le (hn : threshold ≤ N) (i : ℕ) (hi : i ≤ 24) (b : ℚ)
    (hedge : ∀ j ∈ range i, edges.getD (j+1) 0 ≤ b)
    (hb : Sift.ordinary ≤ (b : ℝ)) :
    below N i ≤ (b : ℝ) - Sift.ordinary + 1/10^14 := by
  simp only [below, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine le_trans ?_ (prefix_le hn hb)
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
    have h₁ : (1 : ℝ) ≤ q := by exact_mod_cast hp.one_le
    exact div_nonneg (div_nonneg (log_nonneg h₁) (sub_nonneg.mpr h₁))
      (log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (above hn))))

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

private theorem split_tariff (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, Band.tariff N q / ((q:ℝ)-1) * (log q / log N)) =
      9 * (∑ q ∈ latePrimes N, log q / ((q:ℝ)-1) / log N) +
      0.7924529 * below N 1 + 0.7924528 * below N 2 + 1.0754717 * below N 3 +
      0.3962264 * below N 4 + 0.7924528 * below N 5 + 0.7924529 * below N 6 +
      0.490566 * below N 7 + 0.4150943 * below N 8 + 0.2830189 * below N 10 := by
  simp only [below, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hp, hlo, hhi⟩ := F18.mem_late.mp hq
  rw [Band.tariff, ite_eq_right hlo.not_gt, steps _ ((F18.low_iff (above hn) hp).mpr hhi)]
  ring

/-- Each jump contributes its height times the length of its logarithmic prefix. -/
theorem tariff_log_lt (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, Band.tariff N q / ((q:ℝ)-1) * (log q / log N)) < 2.219553098773 := by
  have h0 : (∑ q ∈ latePrimes N, log q / ((q:ℝ)-1) / log N) ≤
      0.2945 - Sift.ordinary + 1/10^14 :=
    prefix_le hn (show Sift.ordinary ≤ 0.2945 by norm_num [Sift.ordinary])
  have h1 := below_le hn 1 (by decide) (21/200) (by decide +kernel) (by norm_num [Sift.ordinary])
  have h2 := below_le hn 2 (by decide) (239/2000) (by decide +kernel) (by norm_num [Sift.ordinary])
  have h3 := below_le hn 3 (by decide) (269/2000) (by decide +kernel) (by norm_num [Sift.ordinary])
  have h4 := below_le hn 4 (by decide) (571/4000) (by decide +kernel) (by norm_num [Sift.ordinary])
  have h5 := below_le hn 5 (by decide) (607/4000) (by decide +kernel) (by norm_num [Sift.ordinary])
  have h6 := below_le hn 6 (by decide) (667/4000) (by decide +kernel) (by norm_num [Sift.ordinary])
  have h7 := below_le hn 7 (by decide) (147/800) (by decide +kernel) (by norm_num [Sift.ordinary])
  have h8 := below_le hn 8 (by decide) (25/128) (by decide +kernel) (by norm_num [Sift.ordinary])
  have h10 := below_le hn 10 (by decide) (403/2000) (by decide +kernel) (by norm_num [Sift.ordinary])
  rw [split_tariff hn]
  push_cast at h1 h2 h3 h4 h5 h6 h7 h8 h10
  unfold Sift.ordinary at h0 h1 h2 h3 h4 h5 h6 h7 h8 h10
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h10]

/-- A uniform bound for the separated late charge. -/
theorem tariff_log_le (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, Band.tariff N q / ((q:ℝ)-1) * (log q / log N)) ≤ 2.942 :=
  (tariff_log_lt hn).le.trans (by norm_num)

end Article169.I12
