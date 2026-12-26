import Article169.Separated

/-! Reciprocal tariff bounds for the adaptive late levels. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Classical
namespace Article169.I17
open Separated Finset Real Tables Thin Band

variable {N q : ℕ}

theorem late_range (hn : threshold ≤ N) (hq : q ∈ latePrimes N) :
    Sift.ordinary ≤ log q / log N ∧ log q / log N < 0.2945 := by
  obtain ⟨hp, hlo, hhi⟩ := F18.mem_late.mp hq
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp' : (0:ℝ) < q := by exact_mod_cast hp.pos
  have h0 := zero_lt_one.trans hN
  rw [le_div_iff₀ (log_pos hN), div_lt_iff₀ (log_pos hN), ← log_rpow h0, ← log_rpow h0]
  exact ⟨log_le_log (rpow_pos_of_pos h0 _) (Nat.ceil_le.mp hlo),
    log_lt_log hp' (Nat.lt_ceil.mp hhi)⟩

/-- Bracket the late logarithmic moment by subtracting the two prime prefixes. -/
theorem late_moment (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, (log q / log N) / ((q:ℝ)-1)) < 0.2074678 := by
  let l := Cut.low N - 1
  let u := highStart N - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hz : 3 ≤ Cut.low N := R51.three_le_z hn (by norm_num [Sift.ordinary])
  have hl : 2 ≤ l := by unfold l; omega
  have hle : Cut.low N ≤ highStart N :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le
      (by norm_num [Sift.ordinary] : Sift.ordinary ≤ 0.2945))
  have hlu : l ≤ u := Nat.sub_le_sub_right hle 1
  have hsub : l.primesLE ⊆ u.primesLE := by
    intro p hp
    obtain ⟨h,hp'⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h.trans hlu,hp'⟩
  have hlow : Sift.ordinary * log N ≤ log l + 1 := by
    have hh : (Cut.low N:ℝ) ≤ 2*l := by
      exact_mod_cast (show Cut.low N ≤ 2*l by unfold l; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < Cut.low N by omega)) hh
    rw [log_mul (by norm_num) (by exact_mod_cast (show l ≠ 0 by omega))] at hm
    have he : Sift.ordinary * log N ≤ log (Cut.low N) :=
      (R51.log_z hn (by norm_num [Sift.ordinary])).1
    linarith only [hm,he,log_two_lt_d9]
  have hhigh : log u ≤ 0.2945 * log N := by
    rw [← log_rpow h0]
    exact log_le_log (by exact_mod_cast (show 0 < u by omega))
      (Nat.lt_ceil.mp (show u < highStart N by unfold u; omega)).le
  have he : latePrimes N = u.primesLE \ l.primesLE := by
    rw [latePrimes, show primes (highStart N) = u.primesLE from
      Nat.primesBelow_eq_primesLE_sub_one _, show primes (Cut.low N) = l.primesLE from
      Nat.primesBelow_eq_primesLE_sub_one _]
  simp only [he, div_right_comm (log _) (log N) _, ← sum_div]
  rw [sum_sdiff_eq_sub hsub, div_lt_iff₀ (log_pos hN)]
  change Window.B u - Window.B l < _
  unfold Sift.ordinary at hlow
  linarith only [(Window.bracket hl).1, (Window.bracket (hl.trans hlu)).2,
    hlow,hhigh,Sector.at_tower hn]

private theorem below {i : ℕ} {b : ℚ} (hi : i ≤ 24)
    (hedge : ∀ j ∈ range i, edges.getD (j+1) 0 ≤ b) (h : level N q < i) :
    log q / log N < (b:ℝ) := by
  by_contra! hu
  apply h.not_ge
  refine (card_range i).symm.le.trans (card_le_card ?_)
  intro j hj
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hj).trans_le hi),
    ((Rat.cast_le (K := ℝ)).mpr (hedge j hj)).trans hu⟩


/-- After clearing the denominator the slack is concave in the log ratio.
Four tariff ceilings suffice, with the actual ledger breakpoints. -/
theorem majorant (hn : threshold ≤ N) (hq : q ∈ latePrimes N) :
    tariff N q * (0.499 - log q / log N)⁻¹ ≤
      1.8892 * tariff N q + 91.705 * (log q / log N) := by
  let x := log q / log N
  obtain ⟨hp, hlo, hhi⟩ := F18.mem_late.mp hq
  have hl : 0.0870322 ≤ x := le_trans (by norm_num [Sift.ordinary]) (late_range hn hq).1
  have hu : x < 0.2945 := (late_range hn hq).2
  have hi := (F18.low_iff (above hn) hp).mpr hhi
  rw [← div_eq_mul_inv, div_le_iff₀ (show 0 < 0.499 - x by linarith only [hu])]
  let w := max 9 (V20.debit (level N q))
  rw [tariff, ite_eq_right hlo.not_gt]
  change w ≤ (1.8892 * w + 91.705 * x) * (0.499 - x)
  have reduce (v : ℝ) (hv : w ≤ v)
      (h : v ≤ (1.8892 * v + 91.705 * x) * (0.499 - x)) :
      w ≤ (1.8892 * w + 91.705 * x) * (0.499 - x) := by
    have hpos : 0 ≤ 1 - 1.8892 * (0.499 - x) := by linarith only [hl]
    linarith only [h, mul_nonneg (sub_nonneg.mpr hv) hpos]
  by_cases h1 : level N q < 1
  · have h := below (b := 21/200) (by decide : 1 ≤ 24) (by decide +kernel) h1
    push_cast at h
    refine reduce 14.8301887 (max_le (by norm_num) (V20.debit_bounds _).2) ?_
    have hx : x ≤ 0.105 := by change x < _ at h; linarith only [h]
    linarith only [hl,hx,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hx)]
  by_cases h5 : level N q < 5
  · have h := below (b := 607/4000) (by decide : 5 ≤ 24) (by decide +kernel) h5
    push_cast at h
    refine reduce 14.0377358 ?_ ?_
    · unfold w
      generalize level N q = i at *
      interval_cases i <;> norm_num [V20.debit, V20.debits, List.getD]
    · have hx : x ≤ 0.15175 := by change x < _ at h; linarith only [h]
      linarith only [hl,hx,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hx)]
  by_cases h10 : level N q < 10
  · have h := below (b := 403/2000) (by decide : 10 ≤ 24) (by decide +kernel) h10
    push_cast at h
    refine reduce 10.9811321 ?_ ?_
    · unfold w
      generalize level N q = i at *
      interval_cases i <;> norm_num [V20.debit, V20.debits, List.getD]
    · have hx : x ≤ 0.2015 := by change x < _ at h; linarith only [h]
      linarith only [hl,hx,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hx)]
  refine reduce 9 ?_ ?_
  · unfold w
    generalize level N q = i at *
    interval_cases i <;> norm_num [V20.debit, V20.debits, List.getD]
  · linarith only [hl,hu,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le)]

private theorem tariff_nonneg (hq : q ∈ latePrimes N) :
    0 ≤ tariff N q / ((q:ℝ)-1) := by
  obtain ⟨hp,hlo,_⟩ := F18.mem_late.mp hq
  rw [tariff, ite_eq_right hlo.not_gt]
  exact div_nonneg ((show (0:ℝ) ≤ 9 by norm_num).trans (le_max_left _ _))
    (sub_nonneg.mpr (by exact_mod_cast hp.one_le))

theorem reciprocal_lt (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, tariff N q / ((q:ℝ)-1) * (0.499 - log q / log N)⁻¹) < 45.344 := by
  calc
    _ ≤ 1.8892 * (∑ q ∈ latePrimes N, tariff N q / ((q:ℝ)-1)) +
        91.705 * (∑ q ∈ latePrimes N, (log q / log N) / ((q:ℝ)-1)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun q hq => ?_
      rw [div_mul_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (majorant hn hq)
        (sub_nonneg.mpr (by exact_mod_cast (F18.mem_late.mp hq).1.one_le))
    _ < _ := by linarith only [G10.tariff_lt hn, late_moment hn]

theorem reciprocal_subset (hn : threshold ≤ N) {s : Finset ℕ} (hs : s ⊆ latePrimes N) :
    (∑ q ∈ s, tariff N q / ((q:ℝ)-1) * (0.499 - log q / log N)⁻¹) < 45.344 := by
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hs ?_) (reciprocal_lt hn)
  intro q hq _
  exact mul_nonneg (tariff_nonneg hq) (inv_nonneg.mpr (by linarith only [(late_range hn hq).2]))

theorem eligible_lt (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, tariff N q * Z13.a q * (0.499 - log q / log N)⁻¹) < 45.344 := by
  simpa only [Z13.a, mul_one_div] using
    reciprocal_subset hn (s := G19.late N) (filter_subset _ _)

theorem discount_lt (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, tariff N q / ((q:ℝ)-1) *
      (1 + log q / log N / 0.499)⁻¹) < 11.862 := by
  calc
    _ ≤ (∑ q ∈ latePrimes N, tariff N q / ((q:ℝ)-1)) *
        (1 + Sift.ordinary / 0.499)⁻¹ := by
      rw [sum_mul]
      refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (tariff_nonneg hq)
      exact inv_anti₀ (by norm_num [Sift.ordinary])
        (add_le_add_right (div_le_div_of_nonneg_right (late_range hn hq).1
          (by norm_num : (0:ℝ) ≤ 0.499)) 1)
    _ < _ := by
      refine lt_of_lt_of_le (mul_lt_mul_of_pos_right (G10.tariff_lt hn)
        (by norm_num [Sift.ordinary] : 0 < (1 + Sift.ordinary / 0.499)⁻¹)) ?_
      norm_num [Sift.ordinary]

/-- Control both integer roundings in the actual square-root level. -/
theorem adaptive_log (hn : threshold ≤ N) (hq : q ∈ latePrimes N) :
    0 < log (adaptive N q) ∧
    log N / log (adaptive N q) ≤ 2.000001 * (0.499 - log q / log N)⁻¹ := by
  let d := adaptive N q
  have hL := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [hL]
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_trans zero_lt_one (above hn))
  have hp := (F18.mem_late.mp hq).1.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast hp
  have hx := (div_lt_iff₀ hl).mp (late_range hn hq).2
  have hd : limit N < (d+1)^2 * q :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_sqrt' (limit N / q))
  have hu : (N:ℝ)^(0.499:ℝ) < ((d:ℝ)+1)^2 * q := by
    refine (Nat.lt_floor_add_one _).trans_le ?_
    change (limit N:ℝ) + 1 ≤ _
    exact_mod_cast (show limit N + 1 ≤ (d+1)^2 * q from hd)
  have h := log_lt_log (rpow_pos_of_pos hN _) hu
  rw [log_rpow hN, log_mul (by positivity) hq0.ne', log_pow, Nat.cast_ofNat] at h
  have hd1 : 1 ≤ d := by
    by_contra! hz
    rw [show d = 0 by omega, Nat.cast_zero, zero_add, log_one] at h
    linarith only [hx,h,hl]
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have h2 := log_le_log (by positivity : (0:ℝ) < (d:ℝ)+1)
    (show (d:ℝ)+1 ≤ 2*d by linarith only [h1])
  rw [log_mul (by norm_num) (by linarith only [h1])] at h2
  have hpos : 0 < log d := by linarith only [h,h2,hL,hx,log_two_lt_d9]
  refine ⟨hpos, ?_⟩
  have hgap : 0 < 0.499 - log q / log N := by linarith only [(late_range hn hq).2]
  rw [← div_eq_mul_inv, div_le_div_iff₀ hpos hgap, mul_sub, mul_div_cancel₀ _ hl.ne']
  linarith only [h,h2,hL,hx,log_two_lt_d9]

theorem adaptive_lt (hn : threshold ≤ N) {s : Finset ℕ} (hs : s ⊆ latePrimes N) :
    (∑ q ∈ s, tariff N q / ((q:ℝ)-1) * (log N / log (adaptive N q))) < 90.689 := by
  calc
    _ ≤ 2.000001 * ∑ q ∈ s, tariff N q / ((q:ℝ)-1) *
        (0.499 - log q / log N)⁻¹ := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (adaptive_log hn (hs hq)).2 (tariff_nonneg (hs hq))
    _ < _ := by linarith only [reciprocal_subset hn hs]

theorem eligible_adaptive_lt (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, tariff N q * Z13.a q * (log N / log (adaptive N q))) < 90.689 := by
  simpa only [Z13.a, mul_one_div] using
    adaptive_lt hn (s := G19.late N) (filter_subset _ _)

end Article169.I17
