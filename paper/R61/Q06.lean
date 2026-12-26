import R61.Base61

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.BQ06
open Finset
open Article169.Base60 Article169.Base61 Article169.BQ12 Article169.Anchor57

/-- The incidence cardinality is exactly the count of the corresponding label
in the low-label list of a surviving complement. -/
theorem incidence_eq_count {N p i : ℕ} (hp : p ∈ V20.survivors N) (hi : i < 16) :
    Base61.incidence N i p = (V20.low N (N-p)).count i := by
  unfold Base61.incidence
  exact BN01.band_card hp hi

/-- Filtering a list to labels in [3,7) counts the same objects as summing
its exact label counts over that finite interval. -/
theorem marksIn_eq_sum_count (s : List ℕ) :
    BQ12.marksIn s = ∑ i ∈ Ico 3 7, s.count i := by
  unfold BQ12.marksIn
  induction s with
  | nil => simp
  | cons a s ih =>
      simp only [List.filter_cons, List.count_cons]
      have hdec :
          (fun i : ℕ => decide (3 ≤ i ∧ i < 7)) =
            (fun i : ℕ => decide (3 ≤ i) && decide (i < 7)) := by
        funext i
        simp
      rw [hdec] at ih
      by_cases ha : 3 ≤ a ∧ a < 7
      · have ham : a ∈ Ico 3 7 := mem_Ico.mpr ha
        simp [ha]
        rw [ih, sum_add_distrib]
        simp [ham]
      · have ham : a ∉ Ico 3 7 := by simpa [mem_Ico] using ha
        simp [ha]
        rw [ih, sum_add_distrib]
        simp [ham]

/-- The middle cardinality is the sum of the four band incidences. -/
theorem marksIn_eq_incidence_sum {N p : ℕ} (hp : p ∈ V20.survivors N) :
    BQ12.marksIn (V20.low N (N-p)) = ∑ i ∈ Ico 3 7, Base61.incidence N i p := by
  rw [marksIn_eq_sum_count]
  apply sum_congr rfl
  intro i hi
  rw [incidence_eq_count hp]
  exact (mem_Ico.mp hi).2.trans (by decide)

/-- Every nonzero block is the product of the first-band count and the
corresponding incidence cardinality. -/
theorem block_eq_incidence {N i : ℕ} (hi : i ≠ 0) :
    Anchor57.block N i = ∑ p ∈ V20.survivors N,
      (Base60.a N p : ℝ) * (Base61.incidence N i p : ℝ) := by
  rw [BQ13.block_hits N hi]
  rfl

/-- Base61.firstBlock is the exact cross-incidence sum over labels 3 through
6. -/
theorem firstBlock_eq_incidence_sum (N : ℕ) :
    Base61.firstBlock N =
      ∑ p ∈ V20.survivors N, (Base60.a N p : ℝ) *
        (BQ12.marksIn (V20.low N (N-p)) : ℝ) := by
  unfold Base61.firstBlock
  calc
    (∑ i ∈ Ico 3 7, Anchor57.block N i) =
        ∑ i ∈ Ico 3 7, ∑ p ∈ V20.survivors N,
          (Base60.a N p : ℝ) * (Base61.incidence N i p : ℝ) := by
            apply sum_congr rfl
            intro i hi
            apply block_eq_incidence
            have h := (mem_Ico.mp hi).1
            omega
    _ = ∑ p ∈ V20.survivors N, ∑ i ∈ Ico 3 7,
          (Base60.a N p : ℝ) * (Base61.incidence N i p : ℝ) := by
            rw [sum_comm]
    _ = ∑ p ∈ V20.survivors N, (Base60.a N p : ℝ) *
          (BQ12.marksIn (V20.low N (N-p)) : ℝ) := by
            apply sum_congr rfl
            intro p hp
            rw [marksIn_eq_incidence_sum hp, Nat.cast_sum, Finset.mul_sum]

/-- BQ12.second is the exact binomial count of unordered pairs among the
four middle bands, expressed through the same incidence cardinalities. -/
theorem second_eq_incidence_sum (N : ℕ) :
    BQ12.second N =
      ∑ p ∈ V20.survivors N,
        (((∑ i ∈ Ico 3 7, Base61.incidence N i p).choose 2 : ℕ) : ℝ) := by
  unfold BQ12.second
  apply sum_congr rfl
  intro p hp
  exact congrArg (fun n : ℕ => ((n.choose 2 : ℕ) : ℝ))
    (marksIn_eq_incidence_sum hp)

/-- The two R61 terms share one exact per-survivor cardinality identity. -/
theorem firstBlock_add_second (N : ℕ) :
    Base61.firstBlock N + BQ12.second N =
      ∑ p ∈ V20.survivors N,
        ((Base60.a N p : ℝ) * (BQ12.marksIn (V20.low N (N-p)) : ℝ) +
          ((BQ12.marksIn (V20.low N (N-p))).choose 2 : ℝ)) := by
  rw [firstBlock_eq_incidence_sum, BQ12.second, ← sum_add_distrib]

end Article169.BQ06
