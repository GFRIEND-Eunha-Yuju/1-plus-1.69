import Article169.X05

/-! A divisor sum bound for the Selberg endpoint. -/
noncomputable section
set_option autoImplicit false
namespace Article169.Y09
open Finset Sift

variable {D : ℕ} {T : Finset (Finset ℕ)}

private theorem modulus_injOn (hp : ∀ s ∈ T, ∀ p ∈ s, Nat.Prime p) :
    Set.InjOn modulus (↑T : Set (Finset ℕ)) := by
  intro s hs t ht h
  have h₁ : (modulus s).primeFactors = s := Nat.primeFactors_prod (hp s hs)
  have h₂ : (modulus t).primeFactors = t := Nat.primeFactors_prod (hp t ht)
  exact h₁.symm.trans ((congrArg Nat.primeFactors h).trans h₂)

/-- Different subsets give different divisors, including the empty product. -/
theorem pow_card_le_divisors {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) :
    2 ^ s.card ≤ (modulus s).divisors.card := by
  have hpos : 0 < modulus s := prod_pos fun p h => (hp p h).pos
  have hsub : s.powerset.image modulus ⊆ (modulus s).divisors := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset t s (fun p => p) (mem_powerset.mp ht),
      hpos.ne'⟩
  have hinj := modulus_injOn (T := s.powerset) (fun _ ht p h => hp p (mem_powerset.mp ht h))
  rw [← card_powerset, ← card_image_of_injOn hinj]
  exact card_le_card hsub

/-- Count each pair of a positive integer and a divisor in the opposite order. -/
theorem divisor_sum_eq (D : ℕ) :
    (∑ n ∈ Icc 1 D, (n.divisors.card : ℝ)) = ∑ d ∈ Icc 1 D, ((D / d : ℕ) : ℝ) := by
  calc
    _ = ∑ n ∈ Icc 1 D, ∑ d ∈ Icc 1 D, if d ∣ n then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hn₁, hnD⟩ := mem_Icc.mp hn
      have he : (Icc 1 D).filter (fun d => d ∣ n) = n.divisors := by
        ext d
        rw [mem_filter, mem_Icc, Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2, Nat.ne_of_gt hn₁⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn₁,
          (Nat.le_of_dvd hn₁ h.1).trans hnD⟩, h.1⟩⟩
      rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      have he : (Icc 1 D).filter (fun n => d ∣ n) =
          (range D.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
        ext n
        simp only [mem_filter, mem_Icc, mem_range]
        omega
      rw [← sum_filter, he, sum_const, Nat.card_multiples', nsmul_eq_mul, mul_one]

theorem harmonic_bound (D : ℕ) :
    (∑ d ∈ Icc 1 D, (d : ℝ)⁻¹) ≤ 1 + Real.log D := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_le_one_add_log D

theorem divisor_sum_le (D : ℕ) :
    (∑ n ∈ Icc 1 D, (n.divisors.card : ℝ)) ≤ D * (1 + Real.log D) := by
  rw [divisor_sum_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_bound D) (Nat.cast_nonneg D))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (show 0 < (d : ℝ) by exact_mod_cast (mem_Icc.mp hd).1)]
  exact_mod_cast Nat.div_mul_le_self D d

/-- Each support occurs at most once among the positive moduli through D. -/
theorem aggregate (hp : ∀ s ∈ T, ∀ p ∈ s, Nat.Prime p)
    (hd : ∀ s ∈ T, modulus s ≤ D) :
    (∑ s ∈ T, (2 : ℝ) ^ s.card) ≤ D * (1 + Real.log D) := by
  have hsub : T.image modulus ⊆ Icc 1 D := by
    intro d h
    obtain ⟨s, hs, rfl⟩ := mem_image.mp h
    exact mem_Icc.mpr ⟨prod_pos fun p h => (hp s hs p h).pos, hd s hs⟩
  refine le_trans ?_ (divisor_sum_le D)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _))
  rw [sum_image (modulus_injOn hp)]
  exact sum_le_sum fun s hs => by exact_mod_cast pow_card_le_divisors (hp s hs)

/-- A real cutoff may be rounded down before counting the moduli. -/
theorem aggregate_real {x : ℝ} (hx : 1 ≤ x) (hp : ∀ s ∈ T, ∀ p ∈ s, Nat.Prime p)
    (hd : ∀ s ∈ T, (modulus s : ℝ) ≤ x) :
    (∑ s ∈ T, (2 : ℝ) ^ s.card) ≤ x * (1 + Real.log x) := by
  have h₁ : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hx
  have h₂ := Nat.floor_le (zero_le_one.trans hx)
  refine (aggregate hp (fun s hs => Nat.le_floor (hd s hs))).trans ?_
  exact mul_le_mul h₂ (add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le h₁) h₂))
    (add_nonneg zero_le_one (Real.log_nonneg h₁)) (zero_le_one.trans hx)

/-- A uniform coefficient bound gives a squared endpoint estimate for a quadratic plan. -/
theorem endpoint_le {r : ℕ} (v : Quadratic.Plan r) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ s ∈ v.family, |v.weight s| ≤ B) (hd : ∀ s ∈ v.family, modulus s ≤ D) :
    X05.endpoint v ≤ (B * (D * (1 + Real.log D))) ^ 2 := by
  have hp : ∀ s ∈ v.family, ∀ p ∈ s, Nat.Prime p :=
    fun s hs _ h => (mem_filter.mp (v.allowed s hs h)).2
  unfold X05.endpoint
  apply pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (aggregate hp hd) hB)
  rw [mul_sum]
  exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_right (hw s hs) (by positivity)

end Article169.Y09
