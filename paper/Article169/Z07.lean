import Article169.Credit
import Article169.X11

/-! Transfer prime counts in reduced residue classes to the unit-weight sieve.
Only the cost of restricting to the pool is estimated here. -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.Z07
open Finset Real Sift

variable {N d D p : ℕ}

/-- The inclusive prime count π(N; d, a). -/
def piAP (N d a : ℕ) : ℕ :=
  (N.primesLE.filter fun p ↦ p ≡ a [MOD d]).card

/-- Primes in the class of N lost on passing to the pool. -/
def exceptional (N d : ℕ) : Finset ℕ :=
  (N.primesLE \ pool N).filter fun p ↦ p ≡ N [MOD d]

theorem mem_exceptional :
    p ∈ exceptional N d ↔ p ≤ N ∧ p.Prime ∧ (p ∣ N ∨ p = N - 1) ∧ p ≡ N [MOD d] := by
  rw [exceptional, mem_filter, mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨⟨hle, hp⟩, hout⟩, hc⟩
    refine ⟨hle, hp, or_iff_not_imp_left.mpr (fun hd ↦ ?_), hc⟩
    have hne : p ≠ N := fun h ↦ hd (h ▸ dvd_refl N)
    by_contra he
    exact hout (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩, by omega, hd⟩)
  · rintro ⟨hle, hp, he, hc⟩
    refine ⟨⟨⟨hle, hp⟩, fun h ↦ ?_⟩, hc⟩
    obtain ⟨_, hgap, hd⟩ := mem_filter.mp h
    exact he.elim hd (fun _ ↦ by omega)

/-- Subtract exactly the lost primes from the inclusive count, for any modulus. -/
theorem ap_eq_pi_sub (N d : ℕ) :
    ap N (fun _ ↦ 1) d = (piAP N d N : ℝ) - (exceptional N d).card := by
  have hs : pool N ⊆ N.primesLE := by
    intro p hp
    obtain ⟨hr, hpr⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨(mem_range.mp hr).le, hpr⟩
  rw [piAP, exceptional, ← sum_boole, ← sum_boole, sum_sdiff_eq_sub hs, sub_sub_cancel]
  rfl

/-- Every sieve subset gives a positive modulus and a reduced residue class. -/
theorem ap_modulus {t : Finset ℕ} (ht : t ⊆ small N ordinary) :
    0 < modulus t ∧ N.Coprime (modulus t) ∧
    ap N (fun _ ↦ 1) (modulus t) =
      (piAP N (modulus t) N : ℝ) - (exceptional N (modulus t)).card :=
  ⟨Moment.mp (fun q hq ↦ is_prime N ordinary q (ht hq)),
    Sift.coprime (mem_powerset.mpr ht), ap_eq_pi_sub _ _⟩

private theorem omega_le_log (N : ℕ) : (N.primeFactors.card : ℝ) ≤ 2 * log N := by
  by_cases hn : N = 0
  · simp [hn]
  have hp : 2 ^ N.primeFactors.card ≤ N :=
    (pow_card_le_prod N.primeFactors (fun q ↦ q) 2
      (fun _ h ↦ (Nat.prime_of_mem_primeFactors h).two_le)).trans
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd N))
  have hl := log_le_log (by positivity)
    (show (2 : ℝ) ^ N.primeFactors.card ≤ N by exact_mod_cast hp)
  rw [log_pow] at hl
  have hb : (1 : ℝ) / 2 ≤ log 2 := by linarith only [log_two_gt_d9]
  linarith only [hl, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg N.primeFactors.card)]

/-- The endpoint N, if prime, is already counted among the prime divisors of N. -/
theorem abs_ap_sub_pi (N d : ℕ) :
    |ap N (fun _ ↦ 1) d - (piAP N d N : ℝ)| ≤ 1 + 2 * log N := by
  have hs : exceptional N d ⊆ {N - 1} ∪ N.primeFactors := by
    intro p hp
    obtain ⟨hle, hpr, hd | he, _⟩ := mem_exceptional.mp hp
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, hd, (hpr.pos.trans_le hle).ne'⟩)
    · exact mem_union_left _ (mem_singleton.mpr he)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [card_singleton] at hc
  rw [ap_eq_pi_sub, sub_right_comm, sub_self, zero_sub, abs_neg, Nat.abs_cast]
  exact (show ((exceptional N d).card : ℝ) ≤ 1 + N.primeFactors.card by exact_mod_cast hc).trans
    (add_le_add_right (omega_le_log N) _)

private theorem pool_budget (hn : threshold ≤ N) (hD : (D : ℝ) ≤ (N : ℝ) ^ (1/2 : ℝ)) :
    (D : ℝ) * (1 + 2 * log N) ≤ H N / 10^100 := by
  have ht := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [ht]
  have hN : 0 < (N : ℝ) := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg N)).mp hl)
  calc
    _ ≤ (N : ℝ) ^ (1/2 : ℝ) * (1 + log N)^2 :=
      mul_le_mul hD (by nlinarith only [sq_nonneg (log N)]) (by positivity) (by positivity)
    _ ≤ Sector.tiny N := by
      unfold Sector.tiny
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity), log_rpow hN,
        log_div (by positivity) (by positivity), log_pow, log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [Sector.log_cut ht, hl]
    _ ≤ H N / 10^150 := Sector.tiny_bound hn
    _ ≤ _ := div_le_div_of_nonneg_left (P13.hpos (above hn)).le (by positivity) (by norm_num)

/-- Total cost of the pool restriction, including noncoprime moduli. -/
theorem pool_error_le (hn : threshold ≤ N) (hD : (D : ℝ) ≤ (N : ℝ) ^ (1/2 : ℝ)) :
    (∑ d ∈ Icc 1 D, |ap N (fun _ ↦ 1) d - (piAP N d N : ℝ)|) ≤ H N / 10^100 := by
  refine (sum_le_sum (s := Icc 1 D) (fun d _ ↦ abs_ap_sub_pi N d)).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  exact pool_budget hn hD

theorem pool_error_sqrt (hn : threshold ≤ N) :
    (∑ d ∈ Icc 1 (Nat.sqrt N), |ap N (fun _ ↦ 1) d - (piAP N d N : ℝ)|) ≤
      H N / 10^100 := by
  apply pool_error_le hn
  simpa only [Nat.cast_one, Nat.cast_ofNat, pow_one, sq] using
    (P17.ipow (r := Nat.sqrt N) (q := N) (a := 1) (b := 2) (by decide)).mpr
      (by simpa only [pow_one, sq] using Nat.sqrt_le N)

/-- Distinct prime sets give distinct moduli, so the pool cost is paid only once. -/
theorem pool_error_terms (hn : threshold ≤ N) {T : Finset (Finset ℕ)}
    (hs : ∀ t ∈ T, t ⊆ small N ordinary)
    (hd : ∀ t ∈ T, (modulus t : ℝ) ≤ (N : ℝ) ^ (1/2 : ℝ)) :
    (∑ t ∈ T, |ap N (fun _ ↦ 1) (modulus t) - (piAP N (modulus t) N : ℝ)|) ≤
      H N / 10^100 := by
  have hi := V11.modulus_injOn (T := T) fun t ht q hq ↦ is_prime N ordinary q (hs t ht hq)
  have sub : T.image modulus ⊆ Icc 1 (X11.floorPow N (1/2)) := by
    intro d h
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    exact mem_Icc.mpr ⟨(ap_modulus (hs t ht)).1, Nat.le_floor (hd t ht)⟩
  refine le_trans ?_ (pool_error_le (D := X11.floorPow N (1/2)) hn
    (Nat.floor_le (by positivity)))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ ↦ abs_nonneg _)
  rw [sum_image hi]

/-- The error at the fixed reduced class N, before restricting to the pool. -/
def piL1 (N D : ℕ) (M : ℝ) : ℝ :=
  ∑ d ∈ Icc 1 D with N.Coprime d, |(piAP N d N : ℝ) - M / (d.totient : ℝ)|

/-- Keep the same main term on both sides, so the only change is the pool restriction. -/
theorem abs_l1_sub_piL1 (hn : threshold ≤ N) (hD : (D : ℝ) ≤ (N : ℝ) ^ (1/2 : ℝ))
    (M : ℝ) :
    |V11.l1 N D (fun _ ↦ 1) M - piL1 N D M| ≤ H N / 10^100 := by
  rw [V11.l1, piL1, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (pool_error_le hn hD))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun d ↦ N.Coprime d) (Icc 1 D)) fun _ _ _ ↦ abs_nonneg _)
  refine sum_le_sum fun d _ ↦ ?_
  simpa only [Real.norm_eq_abs, sub_sub_sub_cancel_right] using
    abs_norm_sub_norm_le (ap N (fun _ ↦ 1) d - M / (d.totient : ℝ))
      ((piAP N d N : ℝ) - M / (d.totient : ℝ))

/-- Maximum over reduced residues. Adjoining zero also defines the unused case d = 0. -/
def maxError (N d : ℕ) (M : ℝ) : ℝ :=
  let residues := (range d).filter fun a ↦ a.Coprime d
  let errors := residues.image fun a ↦ |(piAP N d a : ℝ) - M / (d.totient : ℝ)|
  (insert 0 errors).max' ⟨0, mem_insert_self _ _⟩

/-- The finite Bombieri–Vinogradov sum, with the main mass supplied by the caller. -/
def bv (N D : ℕ) (M : ℝ) : ℝ := ∑ d ∈ Icc 1 D, maxError N d M

theorem pi_error_le_max {a : ℕ} (hd : 0 < d) (ha : a.Coprime d) (N : ℕ) (M : ℝ) :
    |(piAP N d a : ℝ) - M / (d.totient : ℝ)| ≤ maxError N d M := by
  have hc : (a % d).Coprime d := (Nat.mod_modEq a d).gcd_eq.trans ha
  have he : piAP N d (a % d) = piAP N d a := by
    unfold piAP
    apply congrArg Finset.card
    exact filter_congr fun p _ ↦ ⟨fun h ↦ h.trans (Nat.mod_modEq a d),
      fun h ↦ h.trans (Nat.mod_modEq a d).symm⟩
  apply le_max'
  exact mem_insert_of_mem (mem_image.mpr
    ⟨a % d, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), hc⟩, by rw [he]⟩)

theorem bv_mono {D' : ℕ} (h : D ≤ D') (N : ℕ) (M : ℝ) : bv N D M ≤ bv N D' M :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h)
    fun _ _ _ ↦ le_max' _ _ (mem_insert_self _ _)

/-- A uniform bound on reduced representatives suffices, including zero modulo one. -/
theorem bv_le_of_majorant {M B : ℝ} {E : ℕ → ℝ}
    (hE : ∀ d ∈ Icc 1 D, ∀ a < d, a.Coprime d →
      |(piAP N d a : ℝ) - M / (d.totient : ℝ)| ≤ E d)
    (hB : ∑ d ∈ Icc 1 D, E d ≤ B) : bv N D M ≤ B := by
  refine le_trans (sum_le_sum fun d hd ↦ ?_) hB
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · have hd' : 0 < d := (mem_Icc.mp hd).1
    have hc : (1 % d).Coprime d := (Nat.mod_modEq 1 d).gcd_eq.trans (Nat.coprime_one_left d)
    exact (abs_nonneg _).trans (hE d hd _ (Nat.mod_lt _ hd') hc)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  exact hE d hd a (mem_range.mp (mem_filter.mp ha).1) (mem_filter.mp ha).2

theorem piL1_le_bv (N D : ℕ) (M : ℝ) : piL1 N D M ≤ bv N D M := by
  unfold piL1 bv
  rw [sum_filter]
  refine sum_le_sum fun d hd ↦ ?_
  split
  · exact pi_error_le_max (mem_Icc.mp hd).1 ‹N.Coprime d› N M
  · exact le_max' _ _ (mem_insert_self _ _)

/-- The square-root cutoff controls the pool loss only. The BV sum remains explicit. -/
theorem l1_le_bv (hn : threshold ≤ N) (hD : (D : ℝ) ≤ (N : ℝ) ^ (1/2 : ℝ)) (M : ℝ) :
    V11.l1 N D (fun _ ↦ 1) M ≤ bv N D M + H N / 10^100 := by
  have h := (abs_le.mp (abs_l1_sub_piL1 hn hD M)).2
  linarith only [h, piL1_le_bv N D M]

/-- A logarithmically reduced distribution level. -/
def bvLevel (N B : ℕ) : ℕ := ⌊√(N : ℝ) / (log N)^B⌋₊

/-- Check explicitly that the chosen power of N fits below the BV cutoff. -/
theorem floorPow_le_bvLevel (hn : threshold ≤ N) {α : ℝ} {B : ℕ}
    (hgap : (B : ℝ) * log (log N) ≤ (1/2 - α) * log N) :
    X11.floorPow N α ≤ bvLevel N B := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hN : 0 < (N : ℝ) := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg N)).mp hl)
  apply Nat.floor_mono
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow hN, log_div (by positivity) (by positivity), log_sqrt hN.le, log_pow]
  linarith only [hgap]

/-- Import a finite BV estimate with its own constants, level and main mass.
For the prime-counting normalization take M equal to N.primeCounting. -/
theorem l1_of_classical_bv (hn : threshold ≤ N) {A B : ℕ} {M C : ℝ}
    (hD : D ≤ bvLevel N B)
    (hBV : bv N (bvLevel N B) M ≤ C * N / (log N)^A) :
    V11.l1 N D (fun _ ↦ 1) M ≤ C * N / (log N)^A + H N / 10^100 := by
  have hl : 1 ≤ log N := by linarith only [Sector.at_tower hn]
  have hl' := one_le_pow₀ hl (n := B)
  have hcut : (D : ℝ) ≤ (N : ℝ) ^ (1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    refine (Nat.cast_le.mpr hD).trans ?_
    exact (Nat.floor_le (div_nonneg (sqrt_nonneg _) (zero_le_one.trans hl'))).trans
      (div_le_self (sqrt_nonneg _) hl')
  exact (l1_le_bv hn hcut M).trans (add_le_add_left ((bv_mono hD N M).trans hBV) _)

theorem level_le_half (hn : 0 < N) :
    (X11.level N : ℝ) ≤ (N : ℝ) ^ (1/2 : ℝ) := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hn)
  exact (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg N) (43/100 : ℝ))).trans
    (rpow_le_rpow_of_exponent_le h (by norm_num))

/-- Transfer a classical prime-distribution estimate at the common stopped level. -/
theorem stops_error_le_bv (hn : threshold ≤ N) {b : ℕ} (hb : b ≤ 1) (M : ℝ) :
    |Stops.value N b (fun _ ↦ X11.quarter N) (fun _ ↦ 1) -
      M * V11.density (Stops.terms N b (fun _ ↦ X11.quarter N))| ≤
        bv N (X11.level N) M + H N / 10^100 := by
  have hN : 0 < N := lt_trans zero_lt_one (above hn)
  exact (X11.stops_value_error_le hN hb _ M).trans (l1_le_bv hn (level_le_half hN) M)

/-- The odd stop bounds the unit-weight sieve from below. -/
theorem unit_lower (hn : threshold ≤ N) (M : ℝ) :
    M * V11.density (Stops.terms N 1 (fun _ ↦ X11.quarter N)) -
      (bv N (X11.level N) M + H N / 10^100) ≤ sumAP N (small N ordinary) (fun _ ↦ 1) := by
  have h := (abs_le.mp (stops_error_le_bv hn (b := 1) le_rfl M)).1
  refine le_trans (b := Stops.value N 1 (fun _ ↦ X11.quarter N) (fun _ ↦ 1))
    (by linarith only [h]) ?_
  rw [Stops.value_eq, expand _ _ _ (is_prime N ordinary)]
  refine sum_le_sum fun p _ ↦ ?_
  simp only [mul_one]
  exact (U08.product_bounds _ (is_prime N ordinary) (fun _ ↦ X11.quarter N) (N - p)).1

/-- BV is used only for the constant part of the weight. The signed debit stays explicit. -/
theorem pooled_of_bv (hn : threshold ≤ N) {M B er : ℝ}
    (hBV : bv N (X11.level N) M ≤ B)
    (h : (R - 18 * er) * H N + Credit.debit N ≤
      18 * (M * V11.density (Stops.terms N 1 (fun _ ↦ X11.quarter N)) -
        (B + H N / 10^100))) : Joint.Pooled N er := by
  have he : sumAP N (small N ordinary) (Joint.combined N) =
      18 * sumAP N (small N ordinary) (fun _ ↦ 1) - Credit.debit N := by
    rw [Credit.debit_eq, sub_neg_eq_add, Moment.marked]
    simp only [expand _ _ _ (is_prime N ordinary), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [U04.combined_eq]
    ring
  rw [Joint.pooled_iff N er 0, ← euler, he]
  linarith only [h, hBV, unit_lower hn M]

end Article169.Z07
