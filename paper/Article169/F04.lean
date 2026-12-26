import Article169.Thin

/-! Logarithmic constraints on the ranks of remainders with few low marks. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.F04
open Finset Real Tables

variable {N p q : ℕ}

/-- Equality at edge 16 belongs to the upper band. -/
theorem level16_iff : 16 ≤ level N q ↔ 0.2945 ≤ log q / log N := by
  refine ⟨fun h => ?_, V20.level_ge⟩
  have he := Top.edge_le (by decide : 15 < 24) h
  change ((589 / 2000 : ℚ) : ℝ) ≤ _ at he
  push_cast at he
  exact le_trans (by norm_num) he

/-- Sorting the labels preserves the count of distinct low prime divisors. -/
theorem smallCount_eq (N p : ℕ) :
    Thin.smallCount N p = ((N-p).primeFactors.filter fun q => level N q < 16).card := by
  let l := (N-p).primeFactorsList.dedup
  let test := fun q => decide (level N q < 16)
  have h : ((N-p).primeFactors.filter fun q => level N q < 16) =
      (l.filter test).toFinset := by
    ext q
    simp [l, test]
  have hd : l.Nodup := List.nodup_dedup _
  rw [h, List.toFinset_card_of_nodup (hd.filter test), Thin.smallCount, V20.low, marks,
    ((List.perm_insertionSort (· ≤ ·) _).filter _).length_eq, List.filter_map, List.length_map]
  rfl

/-- Squarefreeness identifies the rank with the number of distinct prime divisors.
Their normalized logarithms sum to log(N-p) / log N, strictly below one. -/
theorem rank_bound (hc : p ∈ Exceptions.clean N) (hr : rough N (N-p)) :
    0.2945 * ((Thin.rank N p : ℝ) - Thin.smallCount N p) +
      Sift.ordinary * Thin.smallCount N p < 1 := by
  obtain ⟨hp, hpN, _, _, hs⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hp.pos.trans hpN) hp.pos
  have hpos := Nat.zero_lt_one.trans hr.1
  have hn : 0 < log N := log_pos (by exact_mod_cast hr.1.trans hm)
  have hne : ∀ q ∈ (N-p).primeFactors, (q : ℝ) ≠ 0 := fun q hq => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hcard : (N-p).primeFactors.card = Thin.rank N p :=
    List.toFinset_card_of_nodup hs.nodup_primeFactorsList
  have h : (∑ q ∈ (N-p).primeFactors, (0.2945 -
      (if level N q < 16 then (1 : ℝ) else 0) * (0.2945 - Sift.ordinary))) < 1 := by
    calc
      _ ≤ ∑ q ∈ (N-p).primeFactors, log q / log N := by
        refine sum_le_sum fun q hq => ?_
        split
        · rw [one_mul, sub_sub_cancel]
          exact hr.2 q hq
        · rename_i hq'
          rw [zero_mul, sub_zero]
          exact level16_iff.mp (le_of_not_gt hq')
      _ < 1 := by
        rw [← sum_div, ← Real.log_prod hne, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hs, div_lt_one hn]
        exact log_lt_log (by exact_mod_cast hpos) (by exact_mod_cast hm)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, ← sum_mul, sum_boole,
    ← smallCount_eq N p] at h
  linarith only [h]

theorem live_bound (hp : p ∈ Angle.live N) :
    0.2945 * ((Thin.rank N p : ℝ) - Thin.smallCount N p) +
      Sift.ordinary * Thin.smallCount N p < 1 :=
  rank_bound (mem_filter.mp hp).1 (mem_filter.mp hp).2.1

theorem core_bound (hp : p ∈ Thin.core N) :
    0.2945 * ((Thin.rank N p : ℝ) - Thin.smallCount N p) +
      Sift.ordinary * Thin.smallCount N p < 1 :=
  rank_bound (mem_filter.mp hp).1 (mem_filter.mp hp).2.1

/-- At most three factors can lie at or above edge 16. -/
theorem rank_le (hc : p ∈ Exceptions.clean N) (hr : rough N (N-p)) :
    Thin.rank N p ≤ Thin.smallCount N p + 3 := by
  have h := rank_bound hc hr
  unfold Sift.ordinary at h
  have ht : (Thin.rank N p : ℝ) < (Thin.smallCount N p : ℝ) + 4 := by
    linarith only [h, Nat.cast_nonneg (α := ℝ) (Thin.smallCount N p)]
  have : Thin.rank N p < Thin.smallCount N p + 4 := by exact_mod_cast ht
  omega

/-- With at most one low mark the live ranks occupy only three cells. -/
theorem angles_cases (hn : threshold ≤ N) (hp : p ∈ Thin.angles N) :
    (Thin.rank N p = 3 ∧ Thin.smallCount N p = 0) ∨
    (Thin.rank N p = 3 ∧ Thin.smallCount N p = 1) ∨
    (Thin.rank N p = 4 ∧ Thin.smallCount N p = 1) := by
  obtain ⟨hl, hs⟩ := mem_filter.mp hp
  have hmin : 3 ≤ Thin.rank N p := (Pricing.live_rank hn hl).1
  obtain ⟨hc, hr, _⟩ := mem_filter.mp hl
  have hmax := rank_le hc hr
  omega

theorem angles_pair (hn : threshold ≤ N) (hp : p ∈ Thin.angles N) :
    (Thin.rank N p, Thin.smallCount N p) = (3, 0) ∨
    (Thin.rank N p, Thin.smallCount N p) = (3, 1) ∨
    (Thin.rank N p, Thin.smallCount N p) = (4, 1) := by
  simpa only [Prod.mk.injEq] using angles_cases hn hp

end Article169.F04
