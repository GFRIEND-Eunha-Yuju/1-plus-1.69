import R70A02

/-! A fresh rank-four slice records the rows whose ordered side primes
straddle the two size thresholds already exposed by `R70A02.straddle_bonus`.
The new content is the global lift from this actual side-prime sum to a
sharper first branch of the rank-four budget. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.R71A02
open Finset Filter Base59 BM19 Anchor57 R66A12
variable {N p : ℕ}

/-- Rank-four active anchors with a low first side and a medium second side. -/
def straddleSlice (N : ℕ) :=
  (active N 4).filter fun p =>
    ∃ s t u : ℕ, rest N p = {s,t,u} ∧ s < t ∧ t < u ∧
      V04.size N s ≤ 0.283 ∧ 0.306 ≤ V04.size N t

/-- Every selected row has the explicit bonus supplied by its three actual
side primes. -/
theorem slice_pointwise (hp : p ∈ straddleSlice N) :
    0.01725 ≤ Article169.R70A02.bonus N p (fun _ => 1.5) := by
  obtain ⟨s,t,u,he,hst,htu,hs,ht⟩ := (mem_filter.mp hp).2
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data (mem_filter.mp hp).1).2.2
  exact Article169.R70A02.straddle_bonus (mem_filter.mp hp).1 hr he hst htu hs ht

/-- The fresh slice pays a controllable amount in the actual rank-four
balanced-payment correction. -/
theorem slice_bonus (N : ℕ) :
    0.01725 * ((straddleSlice N).card : ℝ) ≤
      Article169.R70A02.bonuses N := by
  have hslice :
      0.01725 * ((straddleSlice N).card : ℝ) ≤
        ∑ p ∈ straddleSlice N, Article169.R70A02.bonus N p (fun _ => 1.5) := by
    have h := sum_le_sum (s := straddleSlice N)
      (fun p hp => slice_pointwise hp)
    rw [sum_const,nsmul_eq_mul] at h
    simpa [mul_comm] using h
  have hsub : straddleSlice N ⊆ active N 4 := filter_subset _ _
  have hfull :
      (∑ p ∈ straddleSlice N, Article169.R70A02.bonus N p (fun _ => 1.5)) ≤
        ∑ p ∈ active N 4, Article169.R70A02.bonus N p (fun _ => 1.5) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
      Article169.R70A02.bonus_nonneg (show p ∈ active N 4 from hp)
        (fun _ => 1.5) (fun _ => by norm_num))
  rw [Article169.R70A02.bonuses]
  exact hslice.trans hfull

/-- The straddle slice improves the first branch of the rank-four bound by
charging its actual bonus before the global bill is used. -/
theorem rank_four_slice (hn : threshold ≤ N) :
    0.7950966 * R66A11.rankWeight N 4 ≤
      min (0.565365 * ((active N 4).card : ℝ) +
          R66A12.bill N (balanced N) -
          0.016154625 * ((straddleSlice N).card : ℝ))
        (0.4887878 * ((active N 4).card : ℝ) +
          2 * R66A12.bill N (balanced N)) := by
  have h := Article169.R70A02.rank_four hn
  have hs := slice_bonus N
  have hcharge :
      0.016154625 * ((straddleSlice N).card : ℝ) ≤
        0.9365 * Article169.R70A02.bonuses N := by
    nlinarith only [hs]
  refine le_min ?_ ?_
  · have hleft := h.trans (min_le_left _ _)
    linarith only [hleft,hcharge]
  · exact h.trans (min_le_right _ _)

end Article169.R71A02
