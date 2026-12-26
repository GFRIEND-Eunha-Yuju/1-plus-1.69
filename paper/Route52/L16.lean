import Wider51

/-! Comparing the late Selberg denominators with the common denominator
at the wider level. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.L16
open Finset Real Separated Thin Wider51

variable {N q d D : ℕ}

/-- The early deficit at the wider cutoff is nonnegative. -/
theorem deficit_nonneg (he : Even N) : 0 ≤ deficit N (cutD N) :=
  I11.deficit_nonneg he _

/-- Increasing the cutoff preserves every eligible set of primes. -/
theorem support_mono (N : ℕ) (h : d ≤ D) : G19.support N d ⊆ G19.support N D := by
  intro s hs
  obtain ⟨hf, he⟩ := mem_filter.mp hs
  obtain ⟨hp, hm⟩ := Y15.mem_family.mp hf
  exact mem_filter.mpr ⟨Y15.mem_family.mpr ⟨hp, hm.trans h⟩, he⟩

/-- The Selberg denominator increases with the support cutoff. -/
theorem G_mono (N : ℕ) (h : d ≤ D) :
    Z13.G (G19.support N d) ≤ Z13.G (G19.support N D) := by
  refine sum_le_sum_of_subset_of_nonneg (support_mono N h) fun s hs _ => ?_
  refine prod_nonneg fun p hp => ?_
  have hprime : p.Prime := (mem_filter.mp (Y15.allowed (mem_filter.mp hs).1 hp)).2
  have htwo : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
  have hden : (1 : ℝ) ≤ p - 1 := by linarith
  have hpos := zero_lt_one.trans_le hden
  exact div_nonneg (div_nonneg zero_le_one hpos.le)
    (sub_nonneg.mpr ((div_le_one hpos).mpr hden))

/-- Unit mass decreases once the smaller cutoff contains the empty set. -/
theorem unitMass_anti (he : Even N) (hd : 1 ≤ d) (h : d ≤ D) :
    Reserve51.unitMass N D ≤ Reserve51.unitMass N d :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (I11.mass_positive he hd) (G_mono N h)

/-- Integer division and the integer square root both round down. -/
theorem testD_sq_le (N : ℕ) (hq : 0 < q) :
    (testD N q : ℝ)^2 ≤ (N : ℝ)^(0.4999 : ℝ) / q := by
  apply (le_div_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)).mpr
  have h : testD N q ^ 2 * q ≤ capN N := by
    rw [testD, sq]
    exact (Nat.mul_le_mul_right q (Nat.sqrt_le _)).trans (Nat.div_mul_le_self _ _)
  calc
    _ ≤ (capN N : ℝ) := by exact_mod_cast h
    _ ≤ _ := Nat.floor_le (by positivity)

/-- The lower endpoint for late primes is a ceiling, so equality is allowed. -/
theorem testD_le_cutD (hn : threshold ≤ N) (hq : q ∈ latePrimes N) :
    testD N q ≤ cutD N := by
  obtain ⟨hp, hlo, _⟩ := F18.mem_late.mp hq
  have hN : (0 : ℝ) < N := by exact_mod_cast zero_lt_one.trans (show 1 < N from above hn)
  have hl : (N : ℝ)^Sift.ordinary ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hlo)
  have he : Wider51.exponent + Wider51.exponent = 0.4999 - Sift.ordinary := by
    unfold Wider51.exponent
    ring
  apply Nat.le_floor
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    (testD N q : ℝ)^2 ≤ (N : ℝ)^(0.4999 : ℝ) / q := testD_sq_le N hp.pos
    _ ≤ (N : ℝ)^(0.4999 : ℝ) / (N : ℝ)^Sift.ordinary :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hl
    _ = ((N : ℝ)^Wider51.exponent)^2 := by
      rw [← Real.rpow_sub hN, sq, ← Real.rpow_add hN, he]

/-- Each late prime costs at least its charge at the common cutoff. -/
theorem late_charge_le (hn : threshold ≤ N) (he : Even N) (hq : q ∈ latePrimes N) :
    Band.tariff N q * Z13.a q * Reserve51.unitMass N (cutD N) ≤
      Band.tariff N q * Z13.a q * Reserve51.unitMass N (testD N q) := by
  refine mul_le_mul_of_nonneg_left
    (unitMass_anti he (later_pos hn hq) (testD_le_cutD hn hq)) ?_
  obtain ⟨hp, hlo, _⟩ := F18.mem_late.mp hq
  rw [Band.tariff, ite_eq_right hlo.not_gt]
  exact mul_nonneg ((show (0 : ℝ) ≤ 9 by norm_num).trans (le_max_left _ _))
    (div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le)))

/-- Charging every late prime at the common cutoff retains the full early deficit. -/
theorem mainTerm_le_with_deficit (hn : threshold ≤ N) (he : Even N) :
    Wider51.mainTerm N ≤ (G19.coefficient N (Band.tariff N) - 18 * deficit N (cutD N)) *
      Reserve51.unitMass N (cutD N) := by
  have hlate : (∑ q ∈ G19.late N, Band.tariff N q * Z13.a q) *
      Reserve51.unitMass N (cutD N) ≤
      ∑ q ∈ G19.late N, Band.tariff N q * Z13.a q * Weighted.x N /
        Z13.G (G19.support N (testD N q)) := by
    rw [sum_mul]
    refine sum_le_sum fun q hq => ?_
    rw [mul_div_assoc]
    exact late_charge_le hn he (mem_filter.mp hq).1
  rw [Wider51.mainTerm, G19.coefficient, mul_div_assoc]
  refine (sub_le_sub le_rfl hlate).trans_eq ?_
  unfold Reserve51.unitMass
  ring

/-- The common coefficient times the unit mass bounds the wider main term. -/
theorem mainTerm_le (hn : threshold ≤ N) (he : Even N) :
    Wider51.mainTerm N ≤ G19.coefficient N (Band.tariff N) * Reserve51.unitMass N (cutD N) := by
  refine (mainTerm_le_with_deficit hn he).trans (mul_le_mul_of_nonneg_right
    (sub_le_self _ (mul_nonneg (by norm_num) (deficit_nonneg he))) ?_)
  exact div_nonneg (Nat.cast_nonneg _) (I11.mass_positive he (first_pos hn)).le

end Article169.L16
