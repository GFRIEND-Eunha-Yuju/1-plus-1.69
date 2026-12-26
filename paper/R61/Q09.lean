import R61.Base61

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000
open scoped Classical

namespace Article169.BQ09
open Finset Base57 Base59 Base60 Base61 Anchor57 Single58 BQ12 V20

variable {N p j : ℕ}

def active34 (N : ℕ) := Base59.active N 3 ∪ Base59.active N 4

theorem active_a (hp : p ∈ Base59.active N j) : Base60.a N p = 1 := by
  have h := (mem_filter.mp (mem_filter.mp hp).1).2
  simpa [Base60.a] using h

theorem active_term_zero (hp : p ∈ Base59.active N j) :
    ((Base60.a N p).choose 2 : ℝ) * Base61.c N p = 0 := by
  rw [active_a hp]
  norm_num

theorem active_sum_zero (N j : ℕ) :
    (∑ p ∈ Base59.active N j,
      ((Base60.a N p).choose 2 : ℝ) * Base61.c N p) = 0 := by
  exact sum_eq_zero (fun p hp => active_term_zero hp)

theorem active34_disjoint (N : ℕ) :
    Disjoint (Base59.active N 3) (Base59.active N 4) := by
  refine disjoint_left.mpr ?_
  intro p hp3 hp4
  have h3 := (mem_filter.mp hp3).2
  have h4 := (mem_filter.mp hp4).2
  omega

theorem active34_sum_zero (N : ℕ) :
    (∑ p ∈ active34 N,
      ((Base60.a N p).choose 2 : ℝ) * Base61.c N p) = 0 := by
  unfold active34
  rw [sum_union (active34_disjoint N), active_sum_zero, active_sum_zero]
  norm_num

theorem active34_subset_once (hp : p ∈ active34 N) :
    p ∈ Single58.once N := by
  rcases mem_union.mp hp with hp | hp
  · exact (mem_filter.mp hp).1
  · exact (mem_filter.mp hp).1

theorem active34_card_bound (N : ℕ) :
    ((Base59.active N 3).card : ℝ) + ((Base59.active N 4).card : ℝ) ≤
      (Single58.once N).card := by
  have hsub : active34 N ⊆ Single58.once N :=
    fun _ hp => active34_subset_once hp
  have hcard : (active34 N).card ≤ (Single58.once N).card :=
    card_le_card hsub
  have hsplit : (active34 N).card =
      (Base59.active N 3).card + (Base59.active N 4).card := by
    rw [active34, card_union_of_disjoint (active34_disjoint N)]
  calc
    ((Base59.active N 3).card : ℝ) + ((Base59.active N 4).card : ℝ) =
        (((Base59.active N 3).card + (Base59.active N 4).card : ℕ) : ℝ) := by norm_num
    _ = ((active34 N).card : ℝ) := by rw [hsplit]
    _ ≤ ((Single58.once N).card : ℝ) := by exact_mod_cast hcard

theorem active_subset_survivors (hp : p ∈ active34 N) : p ∈ V20.survivors N := by
  rcases mem_union.mp hp with hp | hp
  · have h₀ : p ∈ Single58.once N := (mem_filter.mp hp).1
    have h₁ : p ∈ Base58.removed N := (mem_filter.mp h₀).1
    have h₂ : p ∈ Base58.hot N := (mem_filter.mp h₁).1
    have h₃ : p ∈ Base57.clean N := (mem_filter.mp h₂).1
    exact (mem_inter.mp h₃).1
  · have h₀ : p ∈ Single58.once N := (mem_filter.mp hp).1
    have h₁ : p ∈ Base58.removed N := (mem_filter.mp h₀).1
    have h₂ : p ∈ Base58.hot N := (mem_filter.mp h₁).1
    have h₃ : p ∈ Base57.clean N := (mem_filter.mp h₂).1
    exact (mem_inter.mp h₃).1

theorem triple_remove_active (N : ℕ) :
    Base61.triple N =
      ∑ p ∈ V20.survivors N \ active34 N,
        ((Base60.a N p).choose 2 : ℝ) * Base61.c N p := by
  unfold Base61.triple
  rw [sum_sdiff_eq_sub (fun _ hp => active_subset_survivors hp), active34_sum_zero]
  ring

theorem middle_card_le (N p : ℕ) :
    (Base61.middle N p).card ≤ (BQ12.strip N).card := by
  exact card_le_card (filter_subset _ _)

theorem triple_term_bound (_hp : p ∈ V20.survivors N) :
    ((Base60.a N p).choose 2 : ℝ) * Base61.c N p ≤
      ((Base60.a N p).choose 2 : ℝ) * ((BQ12.strip N).card : ℝ) := by
  have hc : Base61.c N p ≤ (BQ12.strip N).card := by
    exact middle_card_le N p
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc)
    (Nat.cast_nonneg _)

theorem triple_count_bound (N : ℕ) :
    Base61.triple N ≤
      ∑ p ∈ V20.survivors N \ active34 N,
        ((Base60.a N p).choose 2 : ℝ) * ((BQ12.strip N).card : ℝ) := by
  rw [triple_remove_active N]
  exact sum_le_sum fun p hp => triple_term_bound (mem_sdiff.mp hp).1

theorem third_branch_short_count (hn : threshold ≤ N) (he : Even N)
    (hb : Prefix54.Uniform N)
    (h : ((Base59.active N 3).card : ℝ) + ((Base59.active N 4).card : ℝ) ≤
      0.58584621191 * H N) :
    (3439258 : ℝ) / 10^12 * H N < (Band59.short N).card := by
  linarith only [h,Pool60.candidates hn he hb, BQ19.support_card hn,
    P13.hpos (above hn)]

theorem third_branch_count (hn : threshold ≤ N) (he : Even N)
    (hb : Prefix54.Uniform N)
    (h : ((Base59.active N 3).card : ℝ) + ((Base59.active N 4).card : ℝ) ≤
      0.58584621191 * H N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  refine lt_of_lt_of_le (third_branch_short_count hn he hb h) ?_
  exact Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index, b170]))

end Article169.BQ09
