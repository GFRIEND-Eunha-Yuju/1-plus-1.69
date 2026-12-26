import Article169.Selberg
import Article169.Credit
import Article169.Z09
import Article169.Z02

/-! The Euler product lower bound for the two Selberg residue classes. -/
noncomputable section
set_option autoImplicit false
namespace Article169.K09
open Finset

/-- For positive N, the local corrections on any odd prime support occur in CN. -/
theorem odd_bound {N : ℕ} (hN : 0 < N) (he : Even N) {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ 2 < p) :
    (∏ p ∈ S, X02.factor p) ^ 2 ≤ 2 * CN N * ∏ p ∈ S, (1 - Y15.a N p)⁻¹ := by
  have hc : (∏ p ∈ S, cFactor p) ≤ 1 := by
    refine prod_le_one₀ ?_ (fun _ _ => sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _)))
    intro p hp
    have h : (2 : ℝ) < p := by exact_mod_cast (hs p hp).2
    have h₁ : 0 < (p : ℝ) - 1 := by linarith
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith)))
  let f := fun p : ℕ => ((p : ℝ) - 1) / (p - 2)
  have sub : S.filter (fun p => p ∣ N) ⊆ X02.divisors N := by
    intro p hp
    obtain ⟨h, hd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hs p h).1, hd, hN.ne'⟩, (hs p h).2⟩
  have hf (p : ℕ) (hp : p ∈ X02.divisors N) : 1 ≤ f p := by
    have h : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  have hpos : ∀ p ∈ S.filter (fun p => p ∣ N), 0 ≤ f p :=
    fun p hp => zero_le_one.trans (hf p (sub hp))
  have hcorr := prod_le_prod_of_subset_of_one_le₀ sub hpos (fun p hp _ => hf p hp)
  rw [← Z09.finite_cancel N S (fun p hp => (hs p hp).2), CN, ← mul_assoc 2 C2]
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hcorr (prod_nonneg hpos) ?_) ?_
  · linarith only [hc, P13.c2]
  · linarith only [P13.c2]
  · exact prod_nonneg fun p hp =>
      inv_nonneg.mpr (sub_nonneg.mpr (Y15.a_mem_Ioo he (hs p hp).1).2.le)

/-- At two the two classes coincide, contributing a single factor of two. -/
theorem product_lower {N z : ℕ} (hN : 0 < N) (he : Even N) (hz : 3 ≤ z) :
    (Real.log z)^2 ≤ 4 * CN N * ∏ p ∈ primes z, (1 - Y15.a N p)⁻¹ := by
  have h₂ : 2 ∈ primes z := mem_filter.mpr ⟨mem_range.mpr hz, Nat.prime_two⟩
  have hs : ∀ p ∈ (primes z).erase 2, p.Prime ∧ 2 < p := by
    intro p hp
    have h := (mem_filter.mp (mem_of_mem_erase hp)).2
    exact ⟨h, lt_of_le_of_ne h.two_le (ne_of_mem_erase hp).symm⟩
  have hlog : Real.log z ≤ ∏ p ∈ primes z, X02.factor p := X02.log_le_euler z
  have hl : 0 ≤ Real.log z := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  have hE : X02.factor 2 = 2 := by norm_num [X02.factor]
  have hA : (1 - Y15.a N 2)⁻¹ = 2 := by norm_num [Y15.a, even_iff_two_dvd.mp he]
  rw [← mul_prod_erase _ X02.factor h₂, hE] at hlog
  rw [← mul_prod_erase _ (fun p => (1 - Y15.a N p)⁻¹) h₂, hA]
  linarith only [pow_le_pow_left₀ hl hlog 2, odd_bound hN he hs]

/-- At zero every prime divides N while its prime factor set is empty. -/
theorem zero_failure {z : ℕ} (hz : 3 ≤ z) (hl : 70 ≤ Real.log z) :
    4 * CN 0 * (∏ p ∈ primes z, (1 - Y15.a 0 p)⁻¹) < (Real.log z)^2 := by
  have hc : CN 0 ≤ 1 := by
    simpa [CN] using Moment.finite_ge_c2 ∅ (by simp)
  have hp : ∀ p ∈ primes z, p.Prime := fun _ h => (mem_filter.mp h).2
  have hsub : primes z ⊆ z.primesLE := fun _ h =>
    Nat.mem_primesLE.mpr ⟨(mem_range.mp (mem_filter.mp h).1).le, (mem_filter.mp h).2⟩
  have hprod := (X02.prod_mono hsub (fun _ h => Nat.prime_of_mem_primesLE h)).trans
    (Z02.prefix_le (show 2 ≤ z by omega))
  have hmul := mul_le_mul_of_nonneg_right hc (X02.factor_prod_nonneg hp)
  simp only [Y15.a, dvd_zero, ↓reduceIte, one_div]
  change 4 * CN 0 * (∏ p ∈ primes z, X02.factor p) < _
  linarith only [hmul, hprod, hl, sq_nonneg (Real.log z - 70)]

/-- Evenness alone does not suffice for a uniform bound. -/
theorem zero_counterexample :
    ∃ z : ℕ, 3 ≤ z ∧ 4 * CN 0 * (∏ p ∈ primes z, (1 - Y15.a 0 p)⁻¹) < (Real.log z)^2 := by
  obtain ⟨z, hz, hl⟩ : ∃ z : ℕ, 3 ≤ z ∧ 70 ≤ Real.log z :=
    ⟨threshold, le_trans (by decide : 3 ≤ 4) tower_facts.2.1,
      le_trans (by norm_num : (70 : ℝ) ≤ 10^16) (Sector.at_tower le_rfl)⟩
  exact ⟨z, hz, zero_failure hz hl⟩

end Article169.K09
