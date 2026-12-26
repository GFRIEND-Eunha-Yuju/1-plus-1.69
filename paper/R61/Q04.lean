import R61.Base61

/-! The label-zero to labels three through six block is exactly the
    cross term from Base61. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
open scoped Classical

namespace Article169.BQ04
open Finset Base61
variable {N p i : ℕ}

private theorem strip_fiber (N : ℕ) (hi : i ∈ Ico 3 7) :
    (BQ12.strip N).filter (fun q => Tables.level N q = i) = J12a.band N i := by
  ext q
  simp only [BQ12.strip, J12a.band, mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩,
    fun h => ⟨⟨h.1, h.2.symm ▸ mem_Ico.mp hi⟩, h.2⟩⟩

private theorem middle_fiber (N p : ℕ) (hi : i ∈ Ico 3 7) :
    (middle N p).filter (fun q => Tables.level N q = i) =
      (J12a.band N i).filter (fun q => q ∣ N-p) := by
  ext q
  simp only [middle, mem_filter]
  constructor
  · rintro ⟨⟨hq, hd⟩, hlevel⟩
    have hband : q ∈ J12a.band N i := by
      rw [← strip_fiber N hi]
      exact mem_filter.mpr ⟨hq, hlevel⟩
    exact ⟨hband, hd⟩
  · rintro ⟨hband, hd⟩
    have hf : q ∈ (BQ12.strip N).filter (fun r => Tables.level N r = i) := by
      rw [strip_fiber N hi]
      exact hband
    obtain ⟨hstrip, hlevel⟩ := mem_filter.mp hf
    exact ⟨⟨hstrip, hd⟩, hlevel⟩

private theorem middle_card (N p : ℕ) :
    c N p = ∑ i ∈ Ico 3 7,
      ((J12a.band N i).filter (fun q => q ∣ N-p)).card := by
  have hmap : ∀ q ∈ middle N p, Tables.level N q ∈ Ico 3 7 := by
    intro q hq
    exact mem_Ico.mpr (mem_filter.mp (mem_filter.mp hq).1).2
  rw [c, card_eq_sum_card_fiberwise hmap]
  exact sum_congr rfl fun i hi => by rw [middle_fiber N p hi]

/-- The mixed block from label zero to labels 3, 4, 5, and 6 is exact. -/
theorem cross_eq_firstBlock (N : ℕ) :
    Base61.cross N = Base61.firstBlock N := by
  unfold Base61.cross Base61.firstBlock
  have hi0 : ∀ i ∈ Ico 3 7, i ≠ 0 := by
    intro i hi
    have hi3 : 3 ≤ i := (mem_Ico.mp hi).1
    omega
  rw [sum_congr rfl (fun i hi => BQ13.block_hits N (hi0 i hi))]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [middle_card, Nat.cast_sum, ← mul_sum]

/-- Every term in the exact mixed block is nonnegative. -/
theorem cross_nonneg (N : ℕ) : 0 ≤ Base61.cross N := by
  unfold Base61.cross
  exact sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem firstBlock_nonneg (N : ℕ) : 0 ≤ Base61.firstBlock N := by
  rw [← cross_eq_firstBlock N]
  exact cross_nonneg N

end Article169.BQ04
