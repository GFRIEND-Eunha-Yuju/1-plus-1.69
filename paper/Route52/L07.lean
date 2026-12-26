import Article169

/-! A finite certificate and a telescoping bound for the odd prime product. -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.L07
open Finset

def factor (p : ℕ) : ℝ := 1 + 4 / ((p : ℝ) * (p - 2))

theorem factor_ge_one {p : ℕ} (hp : 2 < p) : 1 ≤ factor p := by
  have h : 0 < (p : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast hp)
  exact le_add_of_nonneg_right (by positivity)

/-- Above 174 it suffices to test coprimality to 174! for an upper bound. -/
private def front := (List.range 30000).filter fun p ↦
  decide (7 ≤ p) && (if p ≤ 174 then @decide (Nat.Prime p) (Nat.decidablePrime' p)
    else decide (p.gcd (Nat.factorial 174) = 1))

private def den (p : ℕ) := p * (p - 2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private theorem cert :
    1000000 * (front.map fun p ↦ den p + 4).prod ≤ 1279712 * (front.map den).prod := by
  decide +kernel

private theorem front_lower {p : ℕ} (hp : p ∈ front.toFinset) : 7 ≤ p := by
  simp only [front, List.mem_toFinset, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq] at hp
  exact hp.2.1

private theorem front_cover {p : ℕ} (hp : p.Prime) (hl : 7 ≤ p) (hu : p < 30000) :
    p ∈ front.toFinset := by
  simp only [front, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  refine ⟨hu, hl, ?_⟩
  split
  · simpa only [decide_eq_true_eq] using hp
  · simpa only [decide_eq_true_eq] using
      (hp.coprime_factorial_of_lt (by omega : 174 < p)).gcd_eq_one

/-- Transfer the exact integer comparison without rounding individual factors. -/
private theorem transfer (l : List ℕ) (hd : l.Nodup) (hl : ∀ p ∈ l.toFinset, 7 ≤ p)
    (hc : 1000000 * (l.map fun p ↦ den p + 4).prod ≤ 1279712 * (l.map den).prod) :
    (∏ p ∈ l.toFinset, factor p) ≤ 1.279712 := by
  have hp (p : ℕ) (hm : p ∈ l.toFinset) : 0 < (den p : ℝ) := by
    have he := hl p hm
    exact_mod_cast Nat.mul_pos (by omega : 0 < p) (by omega : 0 < p - 2)
  have he : (∏ p ∈ l.toFinset, factor p) =
      ((l.map fun p ↦ den p + 4).prod : ℝ) / ((l.map den).prod : ℝ) := by
    rw [← List.prod_toFinset _ hd, ← List.prod_toFinset _ hd, Nat.cast_prod, Nat.cast_prod,
      ← prod_div_distrib]
    refine prod_congr rfl fun p hm ↦ ?_
    rw [Nat.cast_add, add_div, div_self (hp p hm).ne', Nat.cast_ofNat, den, Nat.cast_mul,
      Nat.cast_sub (by have := hl p hm; omega), Nat.cast_ofNat]
    rfl
  have hpos : 0 < ((l.map den).prod : ℝ) := by
    rw [← List.prod_toFinset _ hd, Nat.cast_prod]
    exact prod_pos hp
  have hr := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast only [Nat.cast_mul, Nat.cast_ofNat] at hr
  rw [he, div_le_iff₀ hpos]
  linarith only [hr]

theorem initial (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 7 ≤ p ∧ p < 30000) :
    (∏ p ∈ s, factor p) ≤ 1.279712 := by
  have sub : s ⊆ front.toFinset := fun p h ↦
    front_cover (hs p h).1 (hs p h).2.1 (hs p h).2.2
  have hf : ∀ p ∈ front.toFinset, 1 ≤ factor p :=
    fun p h ↦ factor_ge_one (lt_of_lt_of_le (by decide : 2 < 7) (front_lower h))
  exact (prod_le_prod_of_subset_of_one_le₀ sub
    (fun p h ↦ zero_le_one.trans (hf p (sub h))) (fun p h _ ↦ hf p h)).trans
      (transfer front (List.nodup_range.filter _) (fun _ h ↦ front_lower h) cert)

/-- The majorant telescopes at stride two, and gaps only decrease the product. -/
theorem odd_tail (s : Finset ℕ) {k : ℕ} (hk : 3 < k)
    (hs : ∀ p ∈ s, k ≤ p ∧ p % 2 = 1) :
    (∏ p ∈ s, factor p) ≤ ((k : ℝ) - 1) / (k - 3) := by
  induction s using Finset.induction_on_min generalizing k with
  | empty =>
    have hk' : (3 : ℝ) < k := by exact_mod_cast hk
    rw [prod_empty, one_le_div (by linarith)]
    linarith
  | @insert p s h ih =>
    obtain ⟨hkp, ho⟩ := hs p (mem_insert_self _ _)
    have htail := ih (show 3 < p + 2 by omega) (by
      intro q hq
      have hq' := (hs q (mem_insert_of_mem hq)).2
      have := h q hq
      exact ⟨by omega, hq'⟩)
    have h0 : (3 : ℝ) < k := by exact_mod_cast hk
    have h1 : (k : ℝ) ≤ p := by exact_mod_cast hkp
    have h2 : 0 < (p : ℝ) - 2 := by linarith
    have h3 : 0 < (p : ℝ) - 3 := by linarith
    have h4 : 0 < (p : ℝ) - 1 := by linarith
    rw [Nat.cast_add, Nat.cast_ofNat, show (p : ℝ) + 2 - 1 = p + 1 by ring,
      show (p : ℝ) + 2 - 3 = p - 1 by ring] at htail
    rw [prod_insert (fun he ↦ lt_irrefl p (h p he))]
    calc
      _ ≤ factor p * (((p : ℝ) + 1) / (p - 1)) :=
        mul_le_mul_of_nonneg_left htail (zero_le_one.trans (factor_ge_one (by omega)))
      _ ≤ ((p : ℝ) - 1) / (p - 3) := by
        have hp : 0 < (p : ℝ) := by linarith
        unfold factor
        field_simp
        linarith
      _ ≤ _ := by
        rw [div_le_div_iff₀ h3 (by linarith)]
        linarith only [h1]

/-- Uniform bound on arbitrary finite sets of primes at least seven. -/
theorem finite_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 7 ≤ p) :
    (∏ p ∈ s, factor p) ≤ 1.2798 := by
  have h₁ := initial (s.filter (· < 30000)) (by
    intro p hp
    obtain ⟨h, hu⟩ := mem_filter.mp hp
    exact ⟨(hs p h).1, (hs p h).2, hu⟩)
  have h₂ := odd_tail (s.filter fun p ↦ ¬p < 30000) (by decide : 3 < 30000) (by
    intro p hp
    obtain ⟨h, hu⟩ := mem_filter.mp hp
    exact ⟨le_of_not_gt hu, (hs p h).1.eq_two_or_odd.resolve_left (by omega)⟩)
  have hpos : 0 ≤ ∏ p ∈ s with ¬p < 30000, factor p := by
    refine prod_nonneg fun p hp ↦ zero_le_one.trans (factor_ge_one ?_)
    have := (mem_filter.mp hp).2
    omega
  rw [← prod_filter_mul_prod_filter_not s (· < 30000)]
  exact (mul_le_mul h₁ h₂ hpos (by norm_num)).trans (by norm_num)

theorem product_le (r : ℕ) :
    (∏ p ∈ primes r with 7 ≤ p, (1 + 4 / ((p : ℝ) * (p - 2)))) ≤ 1.2798 :=
  finite_le _ fun _ h ↦ ⟨(mem_filter.mp (mem_filter.mp h).1).2, (mem_filter.mp h).2⟩

theorem product_le_135 (r : ℕ) :
    (∏ p ∈ primes r with 7 ≤ p, (1 + 4 / ((p : ℝ) * (p - 2)))) ≤ 1.35 :=
  (product_le r).trans (by norm_num)

/-- Reinsert the missing initial primes to sharpen any later cutoff. -/
theorem cutoff_le (r : ℕ) {k : ℕ} (hk : 7 ≤ k) :
    (∏ p ∈ primes r with k ≤ p, factor p) ≤
      1.2798 / (∏ p ∈ primes k with 7 ≤ p, factor p) := by
  have hd : Disjoint ((primes r).filter (k ≤ ·)) ((primes k).filter (7 ≤ ·)) := by
    refine disjoint_left.mpr fun p hp h ↦ ?_
    exact (mem_range.mp (mem_filter.mp (mem_filter.mp h).1).1).not_ge (mem_filter.mp hp).2
  have hp : 0 < ∏ p ∈ primes k with 7 ≤ p, factor p := by
    refine prod_pos fun p h ↦ zero_lt_one.trans_le (factor_ge_one ?_)
    exact lt_of_lt_of_le (by decide : 2 < 7) (mem_filter.mp h).2
  rw [le_div_iff₀ hp, ← prod_union hd]
  refine finite_le _ fun p h ↦ ?_
  rcases mem_union.mp h with hr | hl
  · exact ⟨(mem_filter.mp (mem_filter.mp hr).1).2, hk.trans (mem_filter.mp hr).2⟩
  · exact ⟨(mem_filter.mp (mem_filter.mp hl).1).2, (mem_filter.mp hl).2⟩

theorem product_from_11 (r : ℕ) :
    (∏ p ∈ primes r with 11 ≤ p, factor p) ≤ 1.14854 := by
  refine (cutoff_le r (by decide : 7 ≤ 11)).trans ?_
  rw [show (primes 11).filter (7 ≤ ·) = {7} by decide +kernel]
  norm_num [factor]

theorem product_from_13 (r : ℕ) :
    (∏ p ∈ primes r with 13 ≤ p, factor p) ≤ 1.10394 := by
  refine (cutoff_le r (by decide : 7 ≤ 13)).trans ?_
  rw [show (primes 13).filter (7 ≤ ·) = {7, 11} by decide +kernel]
  norm_num [factor]

theorem product_from_17 (r : ℕ) :
    (∏ p ∈ primes r with 17 ≤ p, factor p) ≤ 1.0739 := by
  refine (cutoff_le r (by decide : 7 ≤ 17)).trans ?_
  rw [show (primes 17).filter (7 ≤ ·) = {7, 11, 13} by decide +kernel]
  norm_num [factor]

theorem product_from_29 (r : ℕ) :
    (∏ p ∈ primes r with 29 ≤ p, factor p) ≤ 1.0358 := by
  refine (cutoff_le r (by decide : 7 ≤ 29)).trans ?_
  rw [show (primes 29).filter (7 ≤ ·) = {7, 11, 13, 17, 19, 23} by decide +kernel]
  norm_num [factor]

/-- Retain the exact factors at three and five whenever they occur. -/
theorem small_prefactor (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    (∏ p ∈ s, factor p) ≤
      (if 3 ∈ s then (7 : ℝ) / 3 else 1) * (if 5 ∈ s then 19 / 15 else 1) * 1.2798 := by
  have he : s.filter (· < 7) = ({3, 5} : Finset ℕ).filter (· ∈ s) := by
    ext p
    simp only [mem_filter, mem_insert, mem_singleton]
    by_cases h : p ∈ s
    · obtain ⟨hp, hl⟩ := hs p h
      have ho := hp.eq_two_or_odd
      simp only [h, true_and, and_true]
      omega
    · simp [h]
  have ht := finite_le (s.filter fun p ↦ ¬p < 7) fun p h ↦
    ⟨(hs p (mem_filter.mp h).1).1, le_of_not_gt (mem_filter.mp h).2⟩
  have h3 : factor 3 = 7 / 3 := by norm_num [factor]
  have h5 : factor 5 = 19 / 15 := by norm_num [factor]
  rw [← prod_filter_mul_prod_filter_not s (· < 7), he, prod_filter,
    prod_insert (by decide : 3 ∉ ({5} : Finset ℕ)), prod_singleton, h3, h5]
  exact mul_le_mul_of_nonneg_left ht (by split_ifs <;> norm_num)

theorem product_from_5 (r : ℕ) :
    (∏ p ∈ primes r with 5 ≤ p, factor p) ≤ 1.62108 := by
  let s := (primes r).filter (5 ≤ ·)
  have h3 : 3 ∉ s := fun h ↦ (by decide : ¬ 5 ≤ 3) (mem_filter.mp h).2
  refine (small_prefactor s (fun _ h ↦ ⟨(mem_filter.mp (mem_filter.mp h).1).2,
    lt_of_lt_of_le (by decide : 2 < 5) (mem_filter.mp h).2⟩)).trans ?_
  rw [ite_eq_right h3]
  split <;> norm_num

theorem product_from_3 (r : ℕ) :
    (∏ p ∈ primes r with 3 ≤ p, factor p) ≤ 3.78252 := by
  refine (small_prefactor _ (fun _ h ↦
    ⟨(mem_filter.mp (mem_filter.mp h).1).2, (mem_filter.mp h).2⟩)).trans ?_
  split_ifs <;> norm_num

end Article169.L07
