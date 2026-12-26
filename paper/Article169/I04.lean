import Article169.Separated

/-! Divisor bound for the late coefficients with prime-dependent levels. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.I04
open Separated Finset Thin Sift Y15 Weighted

variable {N b : ℕ} {d : ℕ → ℕ} {v : ℕ → Weights}

private theorem sum_bound {α : Type} {s : Finset α} {f : α → ℝ} {B : ℝ}
    (m : α → ℕ) (hc : (s.filter fun i => m i ∣ b).card ≤ b.divisors.card)
    (hB : 0 ≤ B) (hz : ∀ i ∈ s, ¬ m i ∣ b → f i = 0)
    (hf : ∀ i ∈ s, |f i| ≤ B) :
    |∑ i ∈ s, f i| ≤ tau b * B := by
  have sub : (s.filter fun i => m i ∣ b) ⊆ s := filter_subset _ _
  rw [← sum_subset sub (fun i hi h => hz i hi fun hd => h (mem_filter.mpr ⟨hi, hd⟩))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ s.filter (fun i => m i ∣ b), B := sum_le_sum fun i hi => hf i (sub hi)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hB

/-- Each nonzero term requires the late prime and both support products to divide b. -/
theorem lateC_le (hb : 0 < b)
    (hv : ∀ q ∈ latePrimes N, ∀ s ∈ family (Cut.low N) (d q), |v q s| ≤ 1) :
    |lateC N d v b| ≤ 18 * tau b ^ 3 := by
  have ht : 0 ≤ tau b := Nat.cast_nonneg _
  have hc : ((latePrimes N).filter fun q => q ∣ b).card ≤ b.divisors.card :=
    card_le_card fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, hb.ne'⟩
  dsimp only [lateC, lateForm]
  rw [show 18 * tau b ^ 3 = tau b * (18 * (tau b * (tau b * 1))) by ring]
  refine sum_bound (fun q => q) hc (by positivity) ?_ ?_
  · intro q _ hq
    have ne (a : ℕ) : Nat.lcm q a ≠ b :=
      fun e => hq (Nat.lcm_dvd_iff.mp (dvd_of_eq e)).1
    simp [ne]
  intro q hq
  obtain ⟨hl, hu⟩ := G02.tariff_bounds N q
  have htq : |Band.tariff N q| ≤ 18 := abs_le.mpr ⟨by linarith only [hl], hu⟩
  rw [abs_mul]
  refine mul_le_mul htq ?_ (abs_nonneg _) (by norm_num)
  have hsupp := H03.support_card hb (Cut.low N) (d q)
  refine sum_bound modulus hsupp (by positivity) ?_ ?_
  · intro s _ hs
    refine sum_eq_zero fun t _ => ?_
    have ne : Nat.lcm q (Nat.lcm (modulus s) (modulus t)) ≠ b :=
      fun e => hs (Nat.lcm_dvd_iff.mp (Nat.lcm_dvd_iff.mp (dvd_of_eq e)).2).1
    rw [ite_eq_right ne, mul_zero]
  intro s hs
  refine sum_bound modulus hsupp zero_le_one ?_ ?_
  · intro t _ ht'
    have ne : Nat.lcm q (Nat.lcm (modulus s) (modulus t)) ≠ b :=
      fun e => ht' (Nat.lcm_dvd_iff.mp (Nat.lcm_dvd_iff.mp (dvd_of_eq e)).2).2
    rw [ite_eq_right ne, mul_zero]
  intro t ht'
  split
  · rw [mul_one, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hv q hq s hs)).trans (hv q hq t ht')
  · simp

end Article169.I04
