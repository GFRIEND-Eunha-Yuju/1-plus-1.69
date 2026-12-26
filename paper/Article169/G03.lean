import Article169.Band
import Article169.F10

/-! Exact pool and high-sector sums of the band payment. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.G03
open Finset Band

private theorem sum_cell {s t : Finset ℕ} (ht : t ⊆ s) (x : ℝ) :
    (∑ p ∈ s, if p ∈ t then x else 0) = x * (t.card : ℝ) := by
  have h : s.filter (· ∈ t) = t := by
    ext p
    rw [mem_filter]
    exact ⟨And.right, fun hp => ⟨ht hp, hp⟩⟩
  rw [← sum_filter, h, sum_const, nsmul_eq_mul, mul_comm]

/-- Transpose the singleton sums before subtracting the high sector. -/
theorem sum_pool (N : ℕ) :
    (∑ p ∈ Sift.pool N, pay N p) = raw N + 18 * ((Cut.dead N).card : ℝ) := by
  have hw : whole N ⊆ Sift.pool N := filter_subset _ _
  unfold pay raw
  rw [sum_add_distrib, sub_add_cancel, sum_cell hw, sum_comm]
  refine congrArg (_ + ·) (sum_congr rfl fun q _ => ?_)
  exact sum_cell (show solo N q ⊆ Sift.pool N from filter_subset _ _) _

variable {N p q : ℕ}

theorem whole_disjoint_solo (hq : q ∈ Thin.latePrimes N) :
    Disjoint (whole N) (solo N q) := by
  refine disjoint_left.mpr fun _ hw hs => ?_
  exact (mem_filter.mp hw).2 q (mem_sdiff.mp hq).1 (mem_filter.mp hs).2.1

/-- Every prime factor of a high complement has level 24. -/
theorem dead_subset_whole (hn : threshold ≤ N) : Cut.dead N ⊆ whole N := by
  intro p hp
  obtain ⟨hpool, hh⟩ := mem_filter.mp hp
  refine (F10.mem_base_iff hn).mpr ⟨hpool, ?_⟩
  unfold V20.low
  apply List.filter_eq_nil_iff.mpr
  intro i hi
  rw [Tables.marks, List.mem_insertionSort] at hi
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
  have hf := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.mem_dedup.mp hr)
  rw [Q13.high_level N (N-p) (tower_facts.2.1.trans hn) hh r hf]
  simp

theorem pay_dead (hn : threshold ≤ N) (hp : p ∈ Cut.dead N) : pay N p = 18 := by
  have hw := dead_subset_whole hn hp
  rw [pay, ite_eq_left hw, sum_eq_zero, add_zero]
  exact fun _ hq => ite_eq_right (disjoint_left.mp (whole_disjoint_solo hq) hw)

/-- Removing the high sector costs exactly eighteen per point. -/
theorem sum_dead (hn : threshold ≤ N) :
    (∑ p ∈ Cut.dead N, pay N p) = 18 * ((Cut.dead N).card : ℝ) := by
  rw [sum_congr rfl (fun p hp => pay_dead hn hp), sum_const, nsmul_eq_mul, mul_comm]

end Article169.G03
