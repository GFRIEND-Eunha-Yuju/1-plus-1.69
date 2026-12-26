import Base61

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
open scoped Classical

namespace Article169.R62Q09
open Finset Base57 Base59 Base60 Base61 Anchor57 BQ12 V20

private theorem bands_disjoint {N i j : ℕ} (hij : i ≠ j) :
    Disjoint (J12a.band N i) (J12a.band N j) :=
  disjoint_left.mpr fun _ hi hj =>
    hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

private theorem off_split (N p : ℕ) :
    (Base60.off N p).card =
      ((J12a.band N 1).filter fun q => q ∣ N-p).card +
      ((J12a.band N 2).filter fun q => q ∣ N-p).card := by
  have hu : Base60.other N = J12a.band N 1 ∪ J12a.band N 2 := by
    ext q
    by_cases hq : q ∈ G19.late N
    · simp [Base60.other, Duo55.early, J12a.band, hq]
      omega
    · simp [Base60.other, Duo55.early, J12a.band, hq]
  rw [Base60.off, hu, filter_union]
  exact card_union_of_disjoint ((bands_disjoint (by decide : 1 ≠ 2)).mono
    (filter_subset _ _) (filter_subset _ _))

private theorem pair_support (N p : ℕ) {i : ℕ} (hi : i ≠ 0) :
    (Anchor57.pairs N i).filter (fun x => x.1 ∣ N-p ∧ x.2 ∣ N-p) =
      Anchor57.start N p ×ˢ ((J12a.band N i).filter fun q => q ∣ N-p) := by
  ext x
  simp only [Anchor57.pairs, Anchor57.start, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨hr, hq⟩, _⟩, hdr, hdq⟩
    exact ⟨⟨hr, hdr⟩, hq, hdq⟩
  · rintro ⟨⟨hr, hdr⟩, hq, hdq⟩
    have hne : x.1 ≠ x.2 := fun e =>
      disjoint_left.mp (bands_disjoint hi) hq (e ▸ hr)
    exact ⟨⟨⟨hr, hq⟩, hne⟩, hdr, hdq⟩

private theorem block_hits (N : ℕ) {i : ℕ} (hi : i ≠ 0) :
    Anchor57.block N i = ∑ p ∈ V20.survivors N, (Base60.a N p : ℝ) *
      (((J12a.band N i).filter fun q => q ∣ N-p).card : ℝ) := by
  rw [Anchor57.block, sum_congr rfl (fun _ hx => BM13.actual_of_pair hx), sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_boole, pair_support N p hi, card_product, Nat.cast_mul, Base60.a]

private theorem hits_three (s : List ℕ) :
    Duo55.hits s = s.count 0 + (s.count 1 + s.count 2) := by
  unfold Duo55.hits
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.filter_cons, decide_eq_true_eq, List.count_cons, beq_iff_eq,
      apply_ite List.length, List.length_cons]
    split_ifs <;> omega

/-- Directly proved corrected bridge for the early labels 1 and 2. -/
theorem block12_eq_mixed (N : ℕ) :
    Anchor57.block N 1 + Anchor57.block N 2 = Base60.mixed N := by
  rw [Base60.mixed, block_hits (i := 1) N (by decide : 1 ≠ 0),
    block_hits (i := 2) N (by decide : 2 ≠ 0), ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hcard : Base60.b N p = (Base60.off N p).card := by
    rw [off_split, Base60.b, Base60.h, Base60.a, Anchor57.start,
      BN01.band_card hp (by decide : 0 < 16),
      BN01.band_card hp (by decide : 1 < 16),
      BN01.band_card hp (by decide : 2 < 16), hits_three,
      Nat.add_sub_cancel_left]
  rw [hcard, off_split, Nat.cast_add, mul_add]

private theorem middle_split (N p : ℕ) :
    Base61.middle N p = (Ico 3 7).biUnion (fun i =>
      (J12a.band N i).filter fun q => q ∣ N-p) := by
  ext q
  simp only [Base61.middle, BQ12.strip, J12a.band, mem_filter, mem_biUnion,
    mem_Ico]
  constructor
  · rintro ⟨⟨hq, hlo, hhi⟩, hd⟩
    refine ⟨Tables.level N q, ⟨hlo, hhi⟩, ⟨hq, rfl⟩, hd⟩
  · rintro ⟨i, hi, ⟨hq, hqlevel⟩, hd⟩
    exact ⟨⟨hq, hqlevel ▸ hi.1, hqlevel ▸ hi.2⟩, hd⟩

private theorem incidence_sum (N p : ℕ) :
    Base61.c N p = ∑ i ∈ Ico 3 7, Base61.incidence N i p := by
  rw [Base61.c, middle_split]
  rw [card_biUnion]
  · rfl
  · intro i hi j hj hij
    exact (bands_disjoint (N := N) hij).mono
      (filter_subset _ _) (filter_subset _ _)

/-- Directly proved corrected bridge for the late labels 3 through 6. -/
theorem firstBlock_eq_cross (N : ℕ) :
    Base61.firstBlock N = Base61.cross N := by
  unfold Base61.firstBlock Base61.cross
  calc
    (∑ i ∈ Ico 3 7, Anchor57.block N i) =
        ∑ i ∈ Ico 3 7, ∑ p ∈ V20.survivors N,
          (Base60.a N p : ℝ) * Base61.incidence N i p := by
      refine sum_congr rfl ?_
      intro i hi
      exact block_hits N (by have := mem_Ico.mp hi; omega)
    _ = ∑ p ∈ V20.survivors N, ∑ i ∈ Ico 3 7,
          (Base60.a N p : ℝ) * Base61.incidence N i p := by
      rw [sum_comm]
    _ = ∑ p ∈ V20.survivors N, (Base60.a N p : ℝ) * Base61.c N p := by
      refine sum_congr rfl ?_
      intro p hp
      rw [← Finset.mul_sum]
      have h := congrArg (fun x : ℕ => (x : ℝ)) (incidence_sum N p)
      simp only [Nat.cast_sum] at h
      rw [h, Finset.mul_sum]

/-- `firstBlock` expands to labels 3, 4, 5, and 6. -/
theorem firstBlock_label_range (N : ℕ) :
    Base61.firstBlock N = ∑ i ∈ Ico 3 7, Anchor57.block N i := by
  rfl

/-- Corrected replacement for the stale report entry. -/
theorem corrected_structural_bridges (N : ℕ) :
    (Anchor57.block N 1 + Anchor57.block N 2 = Base60.mixed N) ∧
    (Base61.firstBlock N = ∑ i ∈ Ico 3 7, Anchor57.block N i) ∧
    (Base61.firstBlock N = Base61.cross N) := by
  exact ⟨block12_eq_mixed N, firstBlock_label_range N, firstBlock_eq_cross N⟩

end Article169.R62Q09
