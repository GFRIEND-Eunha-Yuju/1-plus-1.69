import R61.Base61

/-! A shifted Richert accounting on the single-anchor set.  The anchor is
separated from the remaining prime factors, so the fixed shifted payment is
visible before summing over anchors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.BQ16R61
open Anchor57
open BM19
open Finset

/-- The shifted Richert weight after isolating the unique first-band anchor. -/
def shiftedRichert (N p : ℕ) : ℝ :=
  0.178 - (0.2945 - BN19.anchorSum N p) -
    ∑ q ∈ Base59.rest N p, max 0 (0.2945 - V04.size N q)

variable {N p : ℕ}

/-- On a single anchor, the shifted Richert weight is the old boosted weight
minus the uniform shift. -/
theorem point (hp : p ∈ Base59.single N) :
    shiftedRichert N p = BM19.boosted N p - 0.2945 := by
  have h := BQ18.side_weight hp
  unfold shiftedRichert
  norm_num at h ⊢
  linear_combination -1 * h

/-- Summing the new weight is an exact shift of the pure single-anchor mass. -/
theorem sum_eq (N : ℕ) :
    (∑ p ∈ Base59.single N, shiftedRichert N p) =
      Base59.pureMass N - 0.2945 * ((Base59.single N).card : ℝ) := by
  calc
    (∑ p ∈ Base59.single N, shiftedRichert N p) =
        ∑ p ∈ Base59.single N, (BM19.boosted N p - 0.2945) := by
          apply sum_congr rfl
          intro p hp
          exact point hp
    _ = (∑ p ∈ Base59.single N, BM19.boosted N p) -
          ∑ p ∈ Base59.single N, (0.2945 : ℝ) := by
          rw [sum_sub_distrib]
    _ = Base59.pureMass N - 0.2945 * ((Base59.single N).card : ℝ) := by
          rw [Base59.pureMass, sum_const, nsmul_eq_mul]
          ring

end Article169.BQ16R61


namespace Article169.BQ16R61
open Anchor57
open BM19
open Finset
variable {N p : ℕ}

/-- The isolated expression is the standard truncated Richert weight at the
same cutoff. -/
theorem richert_eq (hp : p ∈ Base59.single N) :
    shiftedRichert N p = BQ20.richert N p 0.2945 := by
  have hbelow : p < N := by
    have h := (mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).1).2.1
    omega
  obtain ⟨r, hr⟩ := card_eq_one.mp (mem_filter.mp hp).2
  have hmem : r ∈ start N p := by simp [hr]
  have hsub : start N p ⊆ (N - p).primeFactors := start_subset hbelow
  have hstart :
      (∑ q ∈ start N p, max 0 (0.2945 - V04.size N q)) =
        0.2945 - BN19.anchorSum N p := by
    rw [BN19.anchorSum, hr, sum_singleton, sum_singleton]
    rw [max_eq_right]
    linarith only [(start_size hmem).2]
  have hrest :
      (∑ q ∈ (N - p).primeFactors, max 0 (0.2945 - V04.size N q)) =
        (∑ q ∈ start N p, max 0 (0.2945 - V04.size N q)) +
          ∑ q ∈ Base59.rest N p, max 0 (0.2945 - V04.size N q) := by
    unfold Base59.rest
    rw [sum_sdiff_eq_sub hsub]
    ring
  unfold shiftedRichert BQ20.richert
  rw [hrest, hstart]
  ring

/-- The new weight inherits the negative tail from the Richert certificate. -/
theorem tail (hp : p ∈ Base59.single N)
    (hk : 4 ≤ (N - p).primeFactorsList.length) : shiftedRichert N p < 0 := by
  rw [richert_eq hp]
  exact BQ20.tail hp (by norm_num : (0 : ℝ) ≤ 0.2945) hk

end Article169.BQ16R61
