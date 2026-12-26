import Route55.Duo55

/-! Exact transposition of the singleton charges on the surviving prime pool. -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.BD13
open Finset Sift Tables Thin V20 Duo55

variable {N p q : ℕ}

/-- A sifted progression of unit weight counts the surviving complements
divisible by its modulus. -/
theorem count_eq (N q : ℕ) :
    F11.siftedAP N q (small N ordinary) (fun _ => 1) = S14.count N q := by
  rw [F11.siftedAP, expand _ _ _ (is_prime N ordinary), S14.count, ← sum_boole,
    survivors, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have h : rough N (N-p) ↔ ∀ r ∈ small N ordinary, ¬ r ∣ N-p := root_iff hp ordinary
  simp only [indicator, ← h, ite_mul, one_mul, zero_mul]

/-- No prime dividing the target contributes a hit on the pool. -/
theorem count_zero (hq : q ∈ latePrimes N) (hd : q ∣ N) :
    S14.count N q = 0 := by
  have hem : (survivors N).filter (fun p => q ∣ N-p) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hs,h⟩ := mem_filter.mp hp
    exact F11.not_dvd_of_hit (mem_filter.mp hs).1 (F18.mem_late.mp hq).1 h hd
  rw [S14.count, hem, card_empty, Nat.cast_zero]

/-- The exclusion of primes dividing the target can thus be removed exactly. -/
theorem band_eq (N i : ℕ) :
    J12a.bandCount N i = ∑ q ∈ latePrimes N with level N q = i, S14.count N q := by
  simp only [J12a.bandCount, count_eq]
  refine sum_subset ?_ ?_
  · exact fun q hq => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
  · intro q hq h
    obtain ⟨ht,hi⟩ := mem_filter.mp hq
    exact count_zero ht (by_contra fun hd => h (mem_filter.mpr ⟨mem_filter.mpr ⟨ht,hd⟩,hi⟩))

/-- Transpose any fee schedule across the sixteen disjoint label classes. -/
theorem by_level (hn : threshold ≤ N) (w : ℕ → ℝ) :
    (∑ i ∈ range 16, w i * J12a.bandCount N i) =
      ∑ q ∈ latePrimes N, w (level N q) * S14.count N q := by
  simp only [band_eq, mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hp,_,hu⟩ := F18.mem_late.mp hq
  have hi := (F18.low_iff (above hn) hp).mpr hu
  simp [hi]

theorem trans (hn : threshold ≤ N) :
    Duo55.singles N = ∑ q ∈ Thin.latePrimes N,
      ((Duo55.fee (Tables.level N q) : ℝ) / 10^7) * S14.count N q :=
  by_level hn (fun i => (Duo55.fee i : ℝ) / 10^7)


/-- A list of low labels charges each distinct late prime once, including
distinct primes which receive the same label. -/
theorem fee_eq (hn : threshold ≤ N) (hp : p ∈ survivors N) :
    (((low N (N-p)).map Duo55.fee).sum : ℝ) / 10^7 =
      ∑ q ∈ latePrimes N with q ∣ N-p, (Duo55.fee (level N q) : ℝ) / 10^7 := by
  have hr := (mem_filter.mp hp).2
  have hl := ((F09.low_perm hn hr).map Duo55.fee).sum_eq
  have ht : ((N-p).primeFactors.filter fun q => q ∈ latePrimes N) =
      (latePrimes N).filter fun q => q ∣ N-p := by
    ext q
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2, Nat.dvd_of_mem_primeFactors h.1⟩, fun h =>
      ⟨Nat.mem_primeFactors.mpr ⟨(F18.mem_late.mp h.1).1, h.2, (zero_lt_one.trans hr.1).ne'⟩, h.1⟩⟩
  rw [ht, List.map_map, Function.comp_def, sum_map_toList] at hl
  rw [hl, Int.cast_sum, sum_div]

theorem singles_eq (hn : threshold ≤ N) :
    Duo55.singles N = ∑ p ∈ survivors N, ((((low N (N-p)).map Duo55.fee).sum : ℤ) : ℝ) / 10^7 := by
  symm
  rw [trans hn, sum_congr rfl (fun p hp => fee_eq hn hp)]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- Exact normalized ledger, before comparing the polynomial with the table. -/
theorem value_sum (hn : threshold ≤ N) :
    (∑ p ∈ survivors N, (Duo55.value (low N (N-p)) : ℝ) / 10^7) =
      18 * Book52.sift N ordinary - singles N - 10.65 * moments N := by
  have h (s : List ℕ) : (Duo55.value s : ℝ) / 10^7 =
      18 - ((s.map Duo55.fee).sum : ℝ) / 10^7 - 10.65 * ((hits s).choose 2 : ℝ) := by
    rw [Duo55.value, Int.cast_sub, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    norm_num only [Int.cast_ofNat]
    ring
  simp only [h, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    ← singles_eq hn, Book52.sift, J11a.rough_eq hn, moments]
  ring

theorem signed_eq (N : ℕ) :
    (∑ p ∈ survivors N, W N (N-p)) = sumAP N (small N ordinary) (Joint.combined N) := by
  rw [Joint.on_pool]
  exact sum_filter_of_ne fun p _ h => by_contra fun hr => h (by simp [W,hr])

/-- The polynomial total separates into the ordinary count, the linear fee
and the cost of unordered pairs in the first three bands. -/
theorem ledger_eq (hn : threshold ≤ N) :
    18 * ((survivors N).card : ℝ) - Duo55.singles N - 10.65 * Duo55.moments N =
      ∑ p ∈ survivors N, (Duo55.value (low N (N-p)) : ℝ) / 10^7 := by
  rw [value_sum hn, Book52.sift, J11a.rough_eq hn]

/-- Exact difference between the original signed sum and the proposed bound.
This identity does not assume the pointwise comparison. -/
theorem ledger_gap (hn : threshold ≤ N) :
    sumAP N (small N ordinary) (Joint.combined N) -
      (18 * ((survivors N).card : ℝ) - Duo55.singles N - 10.65 * Duo55.moments N) =
    ∑ p ∈ survivors N,
      ((units (low N (N-p)) - Duo55.value (low N (N-p)) : ℤ) : ℝ) / 10^7 := by
  rw [← signed_eq, ledger_eq hn, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [W, ite_eq_left (mem_filter.mp hp).2, units_low, Int.cast_sub, sub_div]

/-- Pointwise domination on the actual surviving pool suffices. -/
theorem ledger (hn : threshold ≤ N)
    (h : ∀ p ∈ V20.survivors N, Duo55.value (V20.low N (N-p)) ≤ Tables.units (V20.low N (N-p))) :
    18 * ((V20.survivors N).card : ℝ) - Duo55.singles N - 10.65 * Duo55.moments N ≤
      Sift.sumAP N (Sift.small N Sift.ordinary) (Joint.combined N) := by
  rw [← sub_nonneg, ledger_gap hn]
  exact sum_nonneg fun p hp =>
    div_nonneg (by rw [Int.cast_sub]; exact sub_nonneg.mpr (Int.cast_le.mpr (h p hp))) (by norm_num)

end Article169.BD13
