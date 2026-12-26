import Article169.Credit

/-! Density comparison after omitting the prime divisors of N from an interval. -/
noncomputable section
set_option autoImplicit false
namespace Article169.J09
open Finset

/-- Removing a divisor restores the reciprocal of its local density factor. -/
theorem omitted (N : ℕ) {s : Finset ℕ} (hs : ∀ p ∈ s, 2 < p) :
    Q11.density (s.filter (fun p => ¬ p ∣ N)) =
      Q11.density s * ∏ p ∈ s with p ∣ N, ((p : ℝ) - 1) / (p - 2) := by
  unfold Q11.density
  rw [← prod_filter_mul_prod_filter_not s (fun p => p ∣ N), mul_right_comm,
    ← prod_mul_distrib]
  have he : (∏ p ∈ s with p ∣ N,
      (1 - 1 / ((p : ℝ) - 1)) * (((p : ℝ) - 1) / (p - 2))) = 1 := by
    refine prod_eq_one fun p hp => ?_
    have h : (2 : ℝ) < p := by exact_mod_cast hs p (mem_filter.mp hp).1
    have h₁ : 0 < (p : ℝ) - 1 := by linarith
    have h₂ : 0 < (p : ℝ) - 2 := by linarith
    field_simp
    ring
  rw [he, one_mul]

/-- The omitted correction is bounded by the full odd-prime correction in CN. -/
theorem compare_set {N : ℕ} (hN : 0 < N) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    Q11.density s ≤ Q11.density (s.filter (fun p => ¬ p ∣ N)) ∧
    Q11.density (s.filter (fun p => ¬ p ∣ N)) * (65 / 100) ≤ CN N * Q11.density s := by
  let t := s.filter (fun p => p ∣ N)
  let f := fun p : ℕ => ((p : ℝ) - 1) / (p - 2)
  have sub : t ⊆ X02.divisors N := by
    intro p hp
    obtain ⟨h, hd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hs p h).1, hd, hN.ne'⟩, (hs p h).2⟩
  have hf (p : ℕ) (hp : p ∈ X02.divisors N) : 1 ≤ f p := by
    have h : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  have hlo : 1 ≤ ∏ p ∈ t, f p := by
    simpa only [prod_const_one] using
      (prod_le_prod₀ (s := t) (f := fun _ => (1 : ℝ)) (g := f)
        (fun _ _ => zero_le_one) (fun p hp => hf p (sub hp)))
  have hhi : (∏ p ∈ t, f p) ≤ ∏ p ∈ X02.divisors N, f p :=
    prod_le_prod_of_subset_of_one_le₀ sub (fun p hp => zero_le_one.trans (hf p (sub hp)))
      (fun p hp _ => hf p hp)
  have hcn : (65 : ℝ) / 100 * (∏ p ∈ t, f p) ≤ CN N :=
    mul_le_mul P13.c2.le hhi (zero_le_one.trans hlo) (le_trans (by norm_num) P13.c2.le)
  have h0 := Q11.density_nonneg s (fun p hp => (hs p hp).1)
  rw [omitted N (fun p hp => (hs p hp).2)]
  refine ⟨le_mul_of_one_le_right h0 hlo, ?_⟩
  rw [mul_comm (Q11.density s), mul_right_comm, mul_comm _ ((65 : ℝ) / 100)]
  exact mul_le_mul_of_nonneg_right hcn h0

/-- The prime interval is open at q and closed at m, including the empty interval. -/
theorem compare {N q m : ℕ} (hN : 0 < N) (hq : 2 ≤ q) (_hm : q ≤ m) :
    let s := m.primesLE \ q.primesLE
    Q11.density s ≤ Q11.density (s.filter (fun p => ¬ p ∣ N)) ∧
    Q11.density (s.filter (fun p => ¬ p ∣ N)) * (65 / 100) ≤ CN N * Q11.density s := by
  intro s
  refine compare_set hN fun p hp => ?_
  obtain ⟨hm, hout⟩ := mem_sdiff.mp hp
  have hpr := Nat.prime_of_mem_primesLE hm
  exact ⟨hpr, hq.trans_lt (lt_of_not_ge fun h => hout (Nat.mem_primesLE.mpr ⟨h, hpr⟩))⟩

end Article169.J09
