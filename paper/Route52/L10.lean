import Article169

/-! Cost of raising the late debit to the tariff floor of nine. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.L10
open Finset Real Thin Tables V20

variable {N q i : ℕ}

/-- Mertens comparison on the half-open interval from the rounded power
at b to the sixteenth edge. The endpoint loss is uniform in b. -/
theorem suffix_mass_lt (hn : threshold ≤ N) {b C : ℝ}
    (hb : Sift.ordinary ≤ b) (hu : b ≤ 0.2945)
    (hc : 0.2945 < (b - 1/10^15) * exp C) :
    (∑ p ∈ primes (highStart N) \ primes (Cut.z N b), 1 / ((p : ℝ)-1)) < C := by
  let l := Cut.z N b - 1
  let u := highStart N - 1
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hb' : 0.01 ≤ b := le_trans (by norm_num [Sift.ordinary]) hb
  have hz := R51.three_le_z hn hb'
  have hl : 2 ≤ l := by unfold l; omega
  have hle : Cut.z N b ≤ highStart N :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hu)
  have hlu : l ≤ u := Nat.sub_le_sub_right hle 1
  have hlow : (b - 1/10^15) * log N ≤ log l - 5.78 := by
    have h : (Cut.z N b : ℝ) ≤ 2 * l := by
      exact_mod_cast (show Cut.z N b ≤ 2 * l by unfold l; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < Cut.z N b by omega)) h
    rw [log_mul (by norm_num) (by exact_mod_cast (show l ≠ 0 by omega))] at hm
    linarith only [hm, (R51.log_z hn hb').1, log_two_lt_d9, Sector.at_tower hn]
  have hhigh : log u ≤ 0.2945 * log N := by
    rw [← log_rpow h0]
    exact log_le_log (by exact_mod_cast (show 0 < u by omega))
      (Nat.lt_ceil.mp (show u < highStart N by unfold u; omega)).le
  have hv : (b - 1/10^15) / 0.2945 ≤ Window.V l u := by
    rw [div_le_iff₀ (by norm_num)]
    apply le_of_mul_le_mul_right _ (log_pos hN)
    rw [mul_assoc]
    exact (hlow.trans (Window.comparison hl hlu).1).trans
      (mul_le_mul_of_nonneg_left hhigh (Window.V_nonneg l u))
  have hd : 0 < (b - 1/10^15) / 0.2945 :=
    div_pos (by linarith only [hb']) (by norm_num)
  have he : -C < log ((b - 1/10^15) / 0.2945) := by
    rw [lt_log_iff_exp_lt hd, exp_neg, lt_div_iff₀ (by norm_num), inv_mul_eq_div,
      div_lt_iff₀ (exp_pos C)]
    exact hc
  have hp : ∀ p ∈ u.primesLE \ l.primesLE, p.Prime :=
    fun _ h => Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
  rw [show primes (highStart N) = u.primesLE from Nat.primesBelow_eq_primesLE_sub_one _,
    show primes (Cut.z N b) = l.primesLE from Nat.primesBelow_eq_primesLE_sub_one _]
  exact (Z10.mass_le_neg_log hp hd hv).trans_lt ((neg_lt_neg he).trans_eq (neg_neg C))

/-- Equality at a tariff edge is included in the suffix. -/
theorem edge_iff (hn : threshold ≤ N) (hq : q.Prime) (hi : 1 ≤ i) (hi' : i ≤ 24) :
    i ≤ level N q ↔ Cut.z N (edges.getD i 0 : ℝ) ≤ q := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  rw [V18.le_level_iff hi hi', Cut.z, Nat.ceil_le, le_div_iff₀ (log_pos hN),
    ← log_rpow h0, log_le_log_iff (rpow_pos_of_pos h0 _) (by exact_mod_cast hq.pos)]

def tailMass (N i : ℕ) : ℝ :=
  ∑ q ∈ latePrimes N, (if i ≤ level N q then (1 : ℝ) else 0) * (1 / ((q : ℝ)-1))

theorem tailMass_eq (hn : threshold ≤ N) (hi : 1 ≤ i) (hi' : i ≤ 24) :
    tailMass N i = ∑ q ∈ primes (highStart N) \ primes (Cut.z N (edges.getD i 0 : ℝ)),
      1 / ((q : ℝ)-1) := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hb : Sift.ordinary ≤ (edges.getD i 0 : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (V18.edge_gt_floor hi hi')
    push_cast at h
    exact h.le
  have hl : Cut.low N ≤ Cut.z N (edges.getD i 0 : ℝ) :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hb)
  simp only [tailMass, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext q
  rw [mem_filter, F18.mem_late, mem_sdiff]
  simp only [primes, mem_filter, mem_range]
  by_cases hp : q.Prime
  · rw [edge_iff hn hp hi hi']
    grind
  · simp [hp]


/-- Level ten has debit exactly nine. The first positive gap is at level eleven. -/
theorem gap_pos_iff (hn : threshold ≤ N) (hq : q ∈ latePrimes N) :
    0 < max 9 (debit (level N q)) - debit (level N q) ↔ Cut.z N 0.21975 ≤ q := by
  obtain ⟨hp, _, h⟩ := F18.mem_late.mp hq
  have he : (edges.getD 11 0 : ℝ) = 0.21975 := by
    rw [show edges.getD 11 0 = (879/4000 : ℚ) by decide +kernel]
    norm_num
  rw [← he, ← edge_iff hn hp (by decide) (by decide)]
  have hl := (F18.low_iff (above hn) hp).mpr h
  generalize level N q = i at hl ⊢
  interval_cases i <;> norm_num [debit, debits, List.getD]

private theorem steps (i : ℕ) (hi : i < 16) :
    max 9 (debit i) - debit i =
      0.2830189 * (if 11 ≤ i then 1 else 0) +
      0.9056603 * (if 12 ≤ i then 1 else 0) +
      0.7924529 * (if 13 ≤ i then 1 else 0) +
      0.7924528 * (if 14 ≤ i then 1 else 0) +
      3.0566038 * (if 15 ≤ i then 1 else 0) := by
  interval_cases i <;> norm_num [debit, debits, List.getD]

/-- Each upward jump of the gap is charged only on the corresponding suffix. -/
theorem gap_eq (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, (max 9 (debit (level N q)) - debit (level N q)) / ((q : ℝ)-1)) =
      0.2830189 * tailMass N 11 + 0.9056603 * tailMass N 12 +
      0.7924529 * tailMass N 13 + 0.7924528 * tailMass N 14 +
      3.0566038 * tailMass N 15 := by
  simp only [tailMass, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpr, _, hz⟩ := F18.mem_late.mp hp
  rw [steps _ ((F18.low_iff (above hn) hpr).mpr hz)]
  ring

private theorem certificate (hn : threshold ≤ N) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 24)
    (b : ℚ) (he : edges.getD i 0 = b) (hb : Sift.ordinary ≤ (b : ℝ))
    (hu : (b : ℝ) ≤ 0.2945) {C : ℝ} (hc : 0 ≤ C) (k : ℕ)
    (h : 0.2945 < ((b : ℝ) - 1/10^15) * ∑ j ∈ range k, C^j / (j.factorial : ℝ)) :
    tailMass N i < C := by
  rw [tailMass_eq hn hi hi', he]
  apply suffix_mass_lt hn hb hu
  have hpos : 0 ≤ (b : ℝ) - 1/10^15 := by
    unfold Sift.ordinary at hb
    linarith only [hb]
  exact h.trans_le (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hc k) hpos)

set_option maxHeartbeats 2200000 in
theorem gap_lt (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, (max 9 (debit (level N q)) - debit (level N q)) / ((q : ℝ)-1)) <
      0.9262627895554 := by
  have h11 : tailMass N 11 < 0.29278846652636 := by
    apply certificate hn 11 (by decide) (by decide) (879/4000) (by decide +kernel)
      (by norm_num [Sift.ordinary]) (by norm_num) (by norm_num) 13
    norm_num [sum_range_succ, Nat.factorial]
  have h12 : tailMass N 12 < 0.24828724185585 := by
    apply certificate hn 12 (by decide) (by decide) (919/4000) (by decide +kernel)
      (by norm_num [Sift.ordinary]) (by norm_num) (by norm_num) 12
    norm_num [sum_range_succ, Nat.factorial]
  have h13 : tailMass N 13 < 0.19944526287256 := by
    apply certificate hn 13 (by decide) (by decide) (193/800) (by decide +kernel)
      (by norm_num [Sift.ordinary]) (by norm_num) (by norm_num) 11
    norm_num [sum_range_succ, Nat.factorial]
  have h14 : tailMass N 14 < 0.14107859825991 := by
    apply certificate hn 14 (by decide) (by decide) (1023/4000) (by decide +kernel)
      (by norm_num [Sift.ordinary]) (by norm_num) (by norm_num) 11
    norm_num [sum_range_succ, Nat.factorial]
  have h15 : tailMass N 15 < 0.11407599333459 := by
    apply certificate hn 15 (by decide) (by decide) (1051/4000) (by decide +kernel)
      (by norm_num [Sift.ordinary]) (by norm_num) (by norm_num) 10
    norm_num [sum_range_succ, Nat.factorial]
  rw [gap_eq hn]
  linarith only [h11, h12, h13, h14, h15]


theorem gap_nonneg {s : Finset ℕ} (hs : s ⊆ latePrimes N) :
    0 ≤ ∑ q ∈ s, (max 9 (debit (level N q)) - debit (level N q)) / ((q : ℝ)-1) := by
  refine sum_nonneg fun q hq => div_nonneg (sub_nonneg.mpr (le_max_right _ _)) ?_
  exact sub_nonneg.mpr (by exact_mod_cast (F18.mem_late.mp (hs hq)).1.one_le)

/-- Removing ineligible primes cannot increase the cost of the tariff floor. -/
theorem gap_subset_lt (hn : threshold ≤ N) {s : Finset ℕ} (hs : s ⊆ latePrimes N) :
    (∑ q ∈ s, (max 9 (debit (level N q)) - debit (level N q)) / ((q : ℝ)-1)) <
      0.9262627895554 := by
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hs ?_) (gap_lt hn)
  intro q hq _
  exact div_nonneg (sub_nonneg.mpr (le_max_right _ _))
    (sub_nonneg.mpr (by exact_mod_cast (F18.mem_late.mp hq).1.one_le))

theorem eligible_gap_lt (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, (max 9 (debit (level N q)) - debit (level N q)) / ((q : ℝ)-1)) <
      0.9262627895554 :=
  gap_subset_lt hn (filter_subset _ _)

/-- The same estimate in the notation of the one-residue Selberg main term. -/
theorem eligible_lt (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, (Band.tariff N q - debit (level N q)) * Z13.a q) <
      0.9262627895554 := by
  refine lt_of_eq_of_lt (sum_congr rfl fun q hq => ?_) (eligible_gap_lt hn)
  have h := (F18.mem_late.mp (mem_filter.mp hq).1).2.1
  rw [Band.tariff, ite_eq_right h.not_gt, Z13.a, mul_one_div]


/-- Raising the debit decreases the coefficient by precisely the eligible gap. -/
theorem coefficient_gap (hn : threshold ≤ N) :
    G19.coefficient N (fun q => debit (level N q)) - G19.coefficient N (Band.tariff N) ∈
      Set.Ico (0 : ℝ) 0.9262627895554 := by
  have he : G19.coefficient N (fun q => debit (level N q)) -
      G19.coefficient N (Band.tariff N) =
      ∑ q ∈ G19.late N, (Band.tariff N q - debit (level N q)) * Z13.a q := by
    rw [G19.coefficient, G19.coefficient, sub_sub_sub_cancel_left, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => (sub_mul _ _ _).symm
  rw [he]
  refine ⟨?_, eligible_lt hn⟩
  refine sum_nonneg fun q hq => ?_
  obtain ⟨hp, hlo, _⟩ := F18.mem_late.mp (mem_filter.mp hq).1
  rw [Band.tariff, ite_eq_right hlo.not_gt, Z13.a, mul_one_div]
  exact div_nonneg (sub_nonneg.mpr (le_max_right _ _))
    (sub_nonneg.mpr (by exact_mod_cast hp.one_le))

end Article169.L10
