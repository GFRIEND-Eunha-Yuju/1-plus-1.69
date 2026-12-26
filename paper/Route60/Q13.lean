import Route60.Base60

/-! The mixed moment counts ordered pairs from band zero to bands one and two
on the full survivor set. Distinct labels exclude the diagonal. -/
set_option autoImplicit false
open scoped Classical

namespace Article169.BQ13
open Finset Anchor57 Base60

private theorem bands_disjoint {N i j : ℕ} (hij : i ≠ j) :
    Disjoint (J12a.band N i) (J12a.band N j) :=
  disjoint_left.mpr fun _ hi hj =>
    hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

private theorem off_split (N p : ℕ) :
    (off N p).card = ((J12a.band N 1).filter fun q => q ∣ N-p).card +
      ((J12a.band N 2).filter fun q => q ∣ N-p).card := by
  have hu : other N = J12a.band N 1 ∪ J12a.band N 2 := by
    ext q
    by_cases hq : q ∈ G19.late N
    · simp [other, Duo55.early, J12a.band, hq]
      omega
    · simp [other, Duo55.early, J12a.band, hq]
  rw [off, hu, filter_union]
  exact card_union_of_disjoint ((bands_disjoint (by decide : 1 ≠ 2)).mono
    (filter_subset _ _) (filter_subset _ _))

/-- For a nonzero band, the two divisibility conditions give a full product. -/
theorem pair_support (N p : ℕ) {i : ℕ} (hi : i ≠ 0) :
    (pairs N i).filter (fun x => x.1 ∣ N-p ∧ x.2 ∣ N-p) =
      start N p ×ˢ ((J12a.band N i).filter fun q => q ∣ N-p) := by
  ext x
  simp only [pairs, start, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨hr, hq⟩, _⟩, hdr, hdq⟩
    exact ⟨⟨hr, hdr⟩, hq, hdq⟩
  · rintro ⟨⟨hr, hdr⟩, hq, hdq⟩
    have hne : x.1 ≠ x.2 := fun e =>
      disjoint_left.mp (bands_disjoint hi) hq (e ▸ hr)
    exact ⟨⟨⟨hr, hq⟩, hne⟩, hdr, hdq⟩

/-- Transpose one nonzero block without discarding any survivors. -/
theorem block_hits (N : ℕ) {i : ℕ} (hi : i ≠ 0) :
    block N i = ∑ p ∈ V20.survivors N, (a N p : ℝ) *
      (((J12a.band N i).filter fun q => q ∣ N-p).card : ℝ) := by
  rw [block, sum_congr rfl (fun _ hx => BM13.actual_of_pair hx), sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_boole, pair_support N p hi, card_product, Nat.cast_mul, a]

theorem mixed_eq_of_card {N : ℕ}
    (hcard : ∀ p ∈ V20.survivors N, Base60.b N p = (off N p).card) :
    mixed N = Anchor57.block N 1 + Anchor57.block N 2 := by
  rw [mixed, block_hits N (by decide : 1 ≠ 0), block_hits N (by decide : 2 ≠ 0),
    ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [hcard p hp, off_split, Nat.cast_add, mul_add]

private theorem hits_three (s : List ℕ) :
    Duo55.hits s = s.count 0 + (s.count 1 + s.count 2) := by
  unfold Duo55.hits
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.filter_cons, decide_eq_true_eq, List.count_cons, beq_iff_eq,
      apply_ite List.length, List.length_cons]
    split_ifs <;> omega

/-- The three label counts suffice for every N, including empty supports. -/
theorem mixed_eq (N : ℕ) :
    Base60.mixed N = Anchor57.block N 1 + Anchor57.block N 2 := by
  apply mixed_eq_of_card
  intro p hp
  rw [off_split, Base60.b, Base60.h, a, start, BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 1 < 16), BN01.band_card hp (by decide : 2 < 16),
    hits_three, Nat.add_sub_cancel_left]

end Article169.BQ13
