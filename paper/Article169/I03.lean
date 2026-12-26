import Article169.Separated

/-! The early coefficient is the full coefficient restricted to moduli with no late mark. -/

set_option autoImplicit false
namespace Article169.I03
open Separated Finset Sift Thin Y15

variable {N D b r : ℕ} {w : Weights}

private theorem low_subset (N : ℕ) : primes (Cut.low N) ⊆ primes (highStart N) := by
  have h : Cut.low N ≤ highStart N := by
    unfold Cut.low highStart Cut.z
    apply Nat.ceil_mono
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst N
      norm_num [ordinary, Real.zero_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num [ordinary])
  intro p hp
  obtain ⟨hlt, hpr⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hlt).trans_le h), hpr⟩

/-- No late tariff can contribute without its prime dividing the target modulus. -/
theorem earlyC_eq_coeff (h : ∀ r ∈ latePrimes N, ¬ r ∣ b) :
    earlyC N D w b = Weighted.coeff N D w b := by
  have marks (m : ℕ) :
      (∑ r ∈ primes (highStart N), if Nat.lcm r m = b then Band.tariff N r else 0) =
        18 * ∑ r ∈ primes (Cut.low N), (if Nat.lcm r m = b then (1 : ℝ) else 0) := by
    rw [← sum_subset (low_subset N) (by
      intro r hr hout
      exact ite_eq_right fun he => h r (mem_sdiff.mpr ⟨hr, hout⟩)
        (Nat.lcm_dvd_iff.mp (dvd_of_eq he)).1), mul_sum]
    refine sum_congr rfl fun r hr => ?_
    simp [Band.tariff, mem_range.mp (mem_filter.mp hr).1, mul_ite]
  unfold earlyC earlyForm Weighted.coeff G12.coeff
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  simp only [marks, mul_ite, mul_one, mul_zero]

/-- The two early products and the optional early mark all exclude a late prime. -/
theorem earlyC_zero (hr : r ∈ latePrimes N) (hd : r ∣ b) : earlyC N D w b = 0 := by
  obtain ⟨hr', hout⟩ := mem_sdiff.mp hr
  have hp := (mem_filter.mp hr').2
  have avoid {s : Finset ℕ} (hs : s ∈ family (Cut.low N) D) : ¬ r ∣ modulus s := by
    have hpr : ∀ p ∈ s, Nat.Prime p := fun _ h => all_prime hs h
    have he : (modulus s).primeFactors = s := Nat.primeFactors_prod hpr
    intro h
    apply hout
    apply allowed hs
    rw [← he]
    exact hp.mem_primeFactors h (Moment.mp hpr).ne'
  have join {x y : ℕ} (hx : ¬ r ∣ x) (hy : ¬ r ∣ y) : ¬ r ∣ Nat.lcm x y :=
    fun h => (hp.dvd_mul.mp (dvd_trans h (Nat.lcm_dvd_mul x y))).elim hx hy
  have ne {m : ℕ} (hm : ¬ r ∣ m) : m ≠ b := fun e => hm (e.symm ▸ hd)
  unfold earlyC earlyForm
  refine sum_eq_zero fun s hs => sum_eq_zero fun t ht => ?_
  have hm := join (avoid hs) (avoid ht)
  have hq (q : ℕ) (hq : q ∈ primes (Cut.low N)) : ¬ r ∣ q := by
    intro h
    exact hout (((Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hq).2).mp h).symm ▸ hq)
  dsimp only
  rw [ite_eq_right (ne hm), sum_eq_zero (fun q h => ite_eq_right (ne (join (hq q h) hm)))]
  ring

/-- Restricting the full coefficients preserves their divisor bound. -/
theorem earlyC_le (hb : 0 < b) (hw : ∀ s ∈ family (Cut.low N) D, |w s| ≤ 1) :
    |earlyC N D w b| ≤ 36 * Weighted.tau b ^ 3 := by
  by_cases h : ∀ r ∈ latePrimes N, ¬ r ∣ b
  · rw [earlyC_eq_coeff h]
    exact H03.coeff_le hb hw
  push Not at h
  obtain ⟨r, hr, hd⟩ := h
  rw [earlyC_zero hr hd, abs_zero]
  unfold Weighted.tau
  positivity

end Article169.I03
