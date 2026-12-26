import Article169.Band
import Article169.F16

/-! A finite rational certificate and two residue classes for the twin product tail. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.G13
open Finset Y15

private def front := (List.range 1201).filter fun p =>
  @decide (Nat.Prime p) (Nat.decidablePrime' p) && decide (2 < p)

private theorem cert :
    (660229 / 1000000 : ℚ) ≤ (front.map fun p : ℕ => 1 - 1 / ((p : ℚ) - 1)^2).prod := by
  decide +kernel

private theorem front_mem (p : ℕ) :
    p ∈ front.toFinset ↔ p ≤ 1200 ∧ p.Prime ∧ 2 < p := by
  simp only [front, List.mem_toFinset, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq]
  grind

theorem initial (s : Finset ℕ) (hs : ∀ p ∈ s, p ≤ 1200 ∧ p.Prime ∧ 2 < p) :
    0.660229 ≤ ∏ p ∈ s, cFactor p := by
  have sub : s ⊆ front.toFinset := fun p hp => (front_mem p).mpr (hs p hp)
  have hp (p : ℕ) (h : p ∈ front.toFinset) : 0 ≤ cFactor p := by
    have h2 : (2 : ℝ) < p := by exact_mod_cast ((front_mem p).mp h).2.2
    have h1 : 0 < (p : ℝ) - 1 := by linarith
    exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < ((p : ℝ)-1)^2)).mpr
      (one_le_pow₀ (by linarith)))
  refine le_trans ?_ (prod_le_prod_of_subset_of_le_one₀ sub hp
    (fun p _ _ => sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))))
  rw [List.prod_toFinset cFactor (show front.Nodup from List.nodup_range.filter _)]
  have h := (Rat.cast_le (K := ℝ)).mpr cert
  rw [Rat.cast_list_prod, List.map_map] at h
  norm_num only [Function.comp_def, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast,
    Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at h
  rw [show (0.660229 : ℝ) = 660229 / 1000000 by norm_num]
  exact h

/-- Telescope across gaps of at least six in a fixed residue class. -/
private theorem progression (s : Finset ℕ) (i : ℕ) {k : ℕ} (hk : 0 < k)
    (hs : ∀ p ∈ s, k + 6 ≤ p ∧ p % 6 = i) :
    1 - 1 / (6 * (k : ℝ)) ≤ ∏ p ∈ s, cFactor p := by
  induction s using Finset.induction_on_min generalizing k with
  | empty => rw [prod_empty]; exact sub_le_self _ (by positivity)
  | @insert p s h ih =>
    obtain ⟨hl, hi⟩ := hs p (mem_insert_self _ _)
    have hr := ih (show 0 < p by omega) (by
      intro q hq
      have hq' := (hs q (mem_insert_of_mem hq)).2
      have := h q hq
      exact ⟨by omega, hq'⟩)
    have h₀ : (0 : ℝ) < k := by exact_mod_cast hk
    have h₁ : (k : ℝ) + 6 ≤ p := by exact_mod_cast hl
    have h₂ : 0 < (p : ℝ) - 6 := by linarith
    have h₃ : 0 < (p : ℝ) - 1 := by linarith
    have h₄ : 0 < (p : ℝ) := by linarith
    have ht : 1 / ((p : ℝ)-1)^2 ≤ 1 / (6 * ((p : ℝ)-6)) - 1 / (6 * (p : ℝ)) := by
      field_simp
      linarith
    have hu : 1 / (6 * ((p : ℝ)-6)) ≤ 1 / (6 * (k : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hf : 0 ≤ cFactor p :=
      sub_nonneg.mpr ((div_le_one (by positivity : 0 < ((p : ℝ)-1)^2)).mpr
        (one_le_pow₀ (by linarith)))
    rw [prod_insert (fun he => lt_irrefl p (h p he))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr hf)
    unfold cFactor
    have hn : 0 ≤ 1 / ((p : ℝ)-1)^2 * (1 / (6 * (p : ℝ))) := by positivity
    linarith only [ht, hu, hn]

theorem tail (s : Finset ℕ) (hs : ∀ p ∈ s, 1200 < p ∧ p.Prime) :
    (1 - 1 / (6 * 1195 : ℝ))^2 ≤ ∏ p ∈ s, cFactor p := by
  have h (p : ℕ) (hp : p ∈ s) : 1195 + 6 ≤ p ∧ (p % 6 = 1 ∨ p % 6 = 5) := by
    obtain ⟨hl, hpr⟩ := hs p hp
    have h₂ : ¬ 2 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp hd
      omega
    have h₃ : ¬ 3 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp hd
      omega
    omega
  have h₁ := progression (s.filter fun p => p % 6 = 1) 1 (by decide : 0 < 1195)
    (fun p hp => ⟨(h p (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩)
  have h₅ := progression (s.filter fun p => ¬ p % 6 = 1) 5 (by decide : 0 < 1195)
    (fun p hp => ⟨(h p (mem_filter.mp hp).1).1,
      (h p (mem_filter.mp hp).1).2.resolve_left (mem_filter.mp hp).2⟩)
  simp only [Nat.cast_ofNat] at h₁ h₅
  rw [sq, ← prod_filter_mul_prod_filter_not s (fun p => p % 6 = 1)]
  exact mul_le_mul h₁ h₅ (by norm_num) ((by norm_num : (0:ℝ) ≤ 1-1/(6*1195)).trans h₁)

/-- A uniform bound on every finite product of odd prime factors. -/
theorem finite_lower (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    0.66004 ≤ ∏ p ∈ s, cFactor p := by
  have lo := initial (s.filter fun p => p ≤ 1200) fun p hp =>
    ⟨(mem_filter.mp hp).2, hs p (mem_filter.mp hp).1⟩
  have hi := tail (s.filter fun p => ¬ p ≤ 1200) fun p hp =>
    ⟨lt_of_not_ge (mem_filter.mp hp).2, (hs p (mem_filter.mp hp).1).1⟩
  rw [← prod_filter_mul_prod_filter_not s (fun p => p ≤ 1200)]
  refine le_trans ?_ (mul_le_mul lo hi (sq_nonneg _) ((by norm_num : (0:ℝ) ≤ 0.660229).trans lo))
  norm_num

/-- The finite estimates pass to the convergent twin prime product. -/
theorem c2_lower : 0.66004 ≤ C2 := by
  refine ge_of_tendsto P13.product_converges.hasProd (Filter.Eventually.of_forall ?_)
  intro s
  have h := finite_lower (s.image fun p : OddPrime => p.val) (by
    intro p hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    exact q.property)
  have inj : Set.InjOn (fun p : OddPrime => p.val) ↑s := fun _ _ _ _ he => Subtype.ext he
  rw [prod_image inj] at h
  exact h

/-- At odd primes the square of the one-class density leaves just the twin factor. -/
private theorem cancel (N p : ℕ) (hp : 2 < p) :
    (if p ∣ N then ((p:ℝ)-1)/(p-2) else 1) * (1-a N p)⁻¹ *
      (1 - 1 / ((p:ℝ)-1))^2 = cFactor p := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have h0 : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  unfold a cFactor
  by_cases hd : p ∣ N <;> simp only [hd, ↓reduceIte] <;>
    rw [show (1:ℝ) - 1/((p:ℝ)-1) = ((p:ℝ)-2)/(p-1) by field_simp; ring]
  · rw [show (1:ℝ) - 1/(p:ℝ) = ((p:ℝ)-1)/p by field_simp]
    field_simp
    ring
  · rw [show (1:ℝ) - 2/(p:ℝ) = ((p:ℝ)-2)/p by field_simp]
    field_simp
    ring

/-- Keep the finite twin factors in the normalization of the full Selberg mass. -/
theorem product_ge_square {N : ℕ} (hN : 0 < N) (he : Even N) {z : ℕ} (hz : 3 ≤ z) :
    2 * C2^2 ≤ CN N * K13.A N z * Q11.density (M68.odd z)^2 := by
  let s := M68.odd z
  have hs : ∀ p ∈ s, p.Prime ∧ 2 < p := by
    intro p hp
    have h := (mem_filter.mp (mem_of_mem_erase hp)).2
    exact ⟨h, lt_of_le_of_ne h.two_le (ne_of_mem_erase hp).symm⟩
  let f := fun p : ℕ => ((p:ℝ)-1)/(p-2)
  have sub : s.filter (fun p => p ∣ N) ⊆ X02.divisors N := by
    intro p hp
    obtain ⟨h, hd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hs p h).1, hd, hN.ne'⟩, (hs p h).2⟩
  have hf (p : ℕ) (hp : p ∈ X02.divisors N) : 1 ≤ f p := by
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  have hcorr := prod_le_prod_of_subset_of_one_le₀ sub
    (fun p hp => zero_le_one.trans (hf p (sub hp))) (fun p hp _ => hf p hp)
  have hC : 0 ≤ C2 := le_trans (by norm_num) c2_lower
  have hn : C2 * (∏ p ∈ s with p ∣ N, f p) ≤ CN N :=
    mul_le_mul_of_nonneg_left hcorr hC
  have hA : 0 ≤ K13.A N z := prod_nonneg fun p hp =>
    inv_nonneg.mpr (sub_nonneg.mpr (a_mem_Ioo he (mem_filter.mp hp).2).2.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hn hA) (sq_nonneg _))
  have htwo : 2 ∈ primes z := mem_filter.mpr ⟨mem_range.mpr hz, Nat.prime_two⟩
  have heq : K13.A N z = 2 * ∏ p ∈ s, (1-a N p)⁻¹ := by
    rw [K13.A, ← mul_prod_erase _ _ htwo,
      show (1-a N 2)⁻¹ = 2 by norm_num [a, even_iff_two_dvd.mp he]]
    rfl
  have hid : (∏ p ∈ s with p ∣ N, f p) * (∏ p ∈ s, (1-a N p)⁻¹) *
      Q11.density s ^ 2 = ∏ p ∈ s, cFactor p := by
    rw [prod_filter, Q11.density, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun p hp => cancel N p (hs p hp).2
  rw [heq]
  have hc := Moment.finite_ge_c2 s hs
  calc
    _ ≤ 2 * (C2 * ∏ p ∈ s, cFactor p) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hC) (by norm_num)
    _ = _ := by rw [← hid]; change _ = _ * Q11.density s ^ 2; ring

/-- A uniform denominator for every strict cutoff containing the prime two. -/
theorem product_lower_strong {N z : ℕ} (hN : 0 < N) (he : Even N) (hz : 3 ≤ z) :
    0.8713 ≤ CN N * K13.A N z * Q11.density (M68.odd z)^2 := by
  refine le_trans ?_ (product_ge_square hN he hz)
  linarith only [pow_le_pow_left₀ (by norm_num) c2_lower 2]

/-- Rounded version for the denominator in the cutoff estimate. -/
theorem product_lower {N z : ℕ} (hN : 0 < N) (he : Even N) (hz : 3 ≤ z) :
    0.87 ≤ CN N * K13.A N z * Q11.density (M68.odd z)^2 :=
  le_trans (by norm_num) (product_lower_strong hN he hz)

end Article169.G13
