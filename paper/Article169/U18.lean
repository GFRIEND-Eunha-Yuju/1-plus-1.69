import Article169.Pricing

/-! The twenty half-open price bands partition the charged prime factors. -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.U18
open Pricing Tables

def endpoint (i : ℕ) : ℝ := (cuts.getD i 0 : ℝ) / 1838400000

def band (N m i j : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun q =>
    endpoint i ≤ Real.log q / Real.log N ∧ Real.log q / Real.log N < endpoint j

def segment (N m i : ℕ) : Finset ℕ := band N m i (i + 1)

theorem charge_eq (N i m : ℕ) :
    charge N i m = ((segment N m i).card : ℝ) * (penalties.getD i 0 : ℝ) / 10^7 := rfl

private theorem endpoint_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 20) :
    endpoint i ≤ endpoint j := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  have hj' : j < cuts.length := by rw [grid.1]; omega
  have hi' := h.trans hj'
  unfold endpoint
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
  exact (div_lt_div_of_pos_right
    (Nat.cast_lt.mpr (List.pairwise_iff_getElem.mp grid.2.1 i j hi' hj' h))
    (by norm_num)).le

private theorem disjoint_of_lt (N m : ℕ) {i j : ℕ} (h : i < j) (hj : j < 20) :
    Disjoint (segment N m i) (segment N m j) := by
  refine Finset.disjoint_left.mpr ?_
  intro q hi hq
  exact (not_lt_of_ge ((endpoint_le h hj.le).trans (Finset.mem_filter.mp hq).2.1))
    (Finset.mem_filter.mp hi).2.2

theorem pairwise_disjoint (N m : ℕ) :
    (↑(Finset.range 20) : Set ℕ).PairwiseDisjoint (segment N m) := by
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact disjoint_of_lt N m h (Finset.mem_range.mp hj)
  · exact (disjoint_of_lt N m h (Finset.mem_range.mp hi)).symm

private theorem union_prefix (N m k : ℕ) (hk : k ≤ 20) :
    (Finset.range k).biUnion (segment N m) = band N m 0 k := by
  induction k with
  | zero =>
    ext q
    simp [band]
  | succ k ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih (by omega)]
    ext q
    simp only [Finset.mem_union, segment, band, Finset.mem_filter]
    have h₀ := endpoint_le (Nat.zero_le k) (by omega)
    have h₁ := endpoint_le (Nat.le_succ k) hk
    constructor
    · rintro (⟨hq, hl, hr⟩ | ⟨hq, hl, hr⟩)
      · exact ⟨hq, h₀.trans hl, hr⟩
      · exact ⟨hq, hl, hr.trans_le h₁⟩
    · rintro ⟨hq, hl, hr⟩
      rcases lt_or_ge (Real.log q / Real.log N) (endpoint k) with h | h
      · exact Or.inr ⟨hq, hl, h⟩
      · exact Or.inl ⟨hq, h, hr⟩

theorem sum_card_segment (N m : ℕ) :
    ∑ i ∈ Finset.range 20, (segment N m i).card = (band N m 0 20).card := by
  rw [← Finset.card_biUnion (pairwise_disjoint N m), union_prefix N m 20 le_rfl]

theorem penalty_zero : penalties.getD 0 0 = 15849056 := rfl

theorem penalty_le {i : ℕ} (hi : i < 20) : penalties.getD i 0 ≤ 15849056 := by
  have hlen := grid.2.2.2.2.1
  have hi' : i < penalties.length := by rwa [hlen]
  have h₀ : 0 < penalties.length := by rw [hlen]; decide
  rw [List.getD_eq_getElem _ _ hi']
  cases i with
  | zero => exact le_rfl
  | succ i =>
    exact List.pairwise_iff_getElem.mp grid.2.2.2.2.2 0 (i + 1) h₀ hi' (Nat.succ_pos i)

/-- Each distinct prime factor in the full band incurs at most the first price. -/
theorem sum_charge_le (N m : ℕ) :
    ∑ i ∈ Finset.range 20, charge N i m ≤
      (15849056 : ℝ) / 10^7 * ((band N m 0 20).card : ℝ) := by
  rw [← sum_card_segment, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [charge_eq, div_mul_eq_mul_div, mul_comm (15849056 : ℝ)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast penalty_le (Finset.mem_range.mp hi))
      (Nat.cast_nonneg _)) (by positivity)

end Article169.U18
