import Route57.Base57

/-! Upper bounds for the paid logarithmic weight. The triple account
retains each positive score rather than charging its full upper bound. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
open scoped Classical

namespace Article169.BG09
open Finset Base57

variable {N p : ℕ}

/-- Every prime divisor makes a nonnegative payment. -/
theorem score_le (N p : ℕ) : score N p ≤ 0.178 :=
  sub_le_self _ (sum_nonneg fun _ _ => le_max_left _ _)

private theorem sum_cap (N : ℕ) (s : Finset ℕ) :
    (∑ p ∈ s, score N p) ≤ 0.178 * (s.card : ℝ) := by
  calc
    _ ≤ ∑ _p ∈ s, (0.178 : ℝ) := sum_le_sum fun p _ => score_le N p
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Only removed primes can contribute outside the clean survivors.
On the clean set discard nonpositive scores. -/
theorem candidate_sum (hn : threshold ≤ N)
    (h : ∀ p ∈ Base57.clean N, 4 ≤ (N-p).primeFactorsList.length → score N p ≤ 0) :
    total N ≤ (∑ p ∈ Base57.candidates N, score N p) + 0.178 * (H N / 10^107) := by
  have sub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hr : V20.survivors N \ Base57.clean N ⊆ Exceptions.removed N := by
    intro p hp
    obtain ⟨hs, hc⟩ := mem_sdiff.mp hp
    have hpr : p ∈ primes N := (mem_filter.mp (mem_filter.mp hs).1).1
    exact by_contra fun he => hc (mem_inter.mpr ⟨hs, mem_sdiff.mpr ⟨hpr, he⟩⟩)
  have he := (sum_cap N (V20.survivors N \ Base57.clean N)).trans
    (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card hr)).trans
      (Exceptions.removed_card hn)) (by norm_num))
  rw [sum_sdiff_eq_sub sub] at he
  have hc : (∑ p ∈ Base57.clean N, score N p) ≤
      ∑ p ∈ Base57.candidates N, score N p := by
    rw [Base57.candidates, sum_filter]
    refine sum_le_sum fun p hp => ?_
    split
    · exact le_rfl
    · rename_i hout
      exact le_of_not_gt fun hpos =>
        hout ⟨by_contra fun hlen => (h p hp (by omega)).not_gt hpos, hpos⟩
  unfold total
  linarith only [he, hc]

theorem candidates (hn : threshold ≤ N)
    (h : ∀ p ∈ Base57.clean N, 4 ≤ (N-p).primeFactorsList.length → score N p ≤ 0) :
    Base57.total N ≤ 0.178 * ((Base57.candidates N).card : ℝ) + H N / 10^107 := by
  refine (candidate_sum hn h).trans (add_le_add (sum_cap N _) ?_)
  exact mul_le_of_le_one_left ((Nat.cast_nonneg _).trans (Exceptions.removed_card hn))
    (by norm_num)

/-- Outside the triple account, every candidate either meets the exact
ratio or lies in the high sector of the original sieve pool. -/
theorem candidate_cases (hn : threshold ≤ N) (hp : p ∈ Base57.candidates N) :
    p ∈ (primes N).filter (fun q => Fits b170 (N-q)) ∨ p ∈ Cut.dead N ∨
      p ∈ trios N := by
  obtain ⟨hc, hl, _⟩ := mem_filter.mp hp
  obtain ⟨hs, hclean⟩ := mem_inter.mp hc
  obtain ⟨hpool, hrough⟩ := mem_filter.mp hs
  by_cases hd : Sector.high (N-p) N
  · exact Or.inr (Or.inl (mem_filter.mpr ⟨hpool, hd⟩))
  by_cases ht : Two (N-p)
  · have hcore : p ∈ Thin.core N := mem_filter.mpr ⟨hclean, hrough, hd⟩
    exact Or.inl (mem_filter.mpr ⟨(mem_filter.mp hpool).1, (CoreFits.two_iff hn hcore).mp ht⟩)
  have hlive : p ∈ Angle.live N := mem_filter.mpr ⟨hclean, hrough, ht⟩
  exact Or.inr (Or.inr (mem_filter.mpr ⟨hlive, le_antisymm hl (Pricing.live_rank hn hlive).1⟩))

/-- Retain the positive scores of triples and bound only the other candidates
by the uniform cap. -/
theorem candidate_cost (hn : threshold ≤ N) :
    (∑ p ∈ Base57.candidates N, score N p) ≤
      0.178 * (D b170 N : ℝ) + 0.178 * ((Cut.dead N).card : ℝ) + due N := by
  let t := (Base57.candidates N).filter fun p => p ∈ trios N
  let g := (primes N).filter fun p => Fits b170 (N-p)
  have hs : Base57.candidates N \ t ⊆ g ∪ Cut.dead N := by
    intro p hp
    obtain ⟨hc, ht⟩ := mem_sdiff.mp hp
    rcases candidate_cases hn hc with hf | hd | hl
    · exact mem_union_left _ hf
    · exact mem_union_right _ hd
    · exact (ht (mem_filter.mpr ⟨hc, hl⟩)).elim
  have hcard : ((Base57.candidates N \ t).card : ℝ) ≤
      (D b170 N : ℝ) + ((Cut.dead N).card : ℝ) := by
    have hh : (Base57.candidates N \ t).card ≤ D b170 N + (Cut.dead N).card :=
      (card_le_card hs).trans (card_union_le _ _)
    exact_mod_cast hh
  have hrest := (sum_cap N (Base57.candidates N \ t)).trans
    (mul_le_mul_of_nonneg_left hcard (by norm_num))
  rw [sum_sdiff_eq_sub (show t ⊆ Base57.candidates N from filter_subset _ _)] at hrest
  have ht : (∑ p ∈ t, score N p) ≤ due N := by
    calc
      _ ≤ ∑ p ∈ t, max (score N p) 0 := sum_le_sum fun _ _ => le_max_left _ _
      _ ≤ due N := sum_le_sum_of_subset_of_nonneg
        (show t ⊆ trios N from fun _ hp => (mem_filter.mp hp).2)
        fun _ _ _ => le_max_right _ _
  linarith only [hrest, ht]

/-- The pool version keeps the factor 0.178 on the exceptional allowance. -/
theorem balance_dead (hn : threshold ≤ N)
    (h : ∀ p ∈ Base57.clean N, 4 ≤ (N-p).primeFactorsList.length → score N p ≤ 0) :
    Base57.total N ≤ 0.178 * (D b170 N : ℝ) + 0.178 * ((Cut.dead N).card : ℝ) +
      Base57.due N + 0.178 * (H N / 10^107) :=
  (candidate_sum hn h).trans (add_le_add (candidate_cost hn) le_rfl)

theorem balance (hn : threshold ≤ N)
    (h : ∀ p ∈ Base57.clean N, 4 ≤ (N-p).primeFactorsList.length → score N p ≤ 0) :
    Base57.total N ≤ 0.178 * (D b170 N : ℝ) + 0.178 * (Sector.highB N : ℝ) +
      Base57.due N + H N / 10^107 := by
  have hd : ((Cut.dead N).card : ℝ) ≤ Sector.highB N := Nat.cast_le.mpr (R56.dead_card_le N)
  linarith only [balance_dead hn h, hd, P13.hpos (above hn)]

/-- On clean survivors the distinct prime factors account for the full rank.
The sum of their normalized logarithms is strictly less than one. -/
theorem score_rank (hp : p ∈ Base57.clean N) :
    score N p < 1.178 - 0.2945 * ((N-p).primeFactorsList.length : ℝ) := by
  obtain ⟨hs, hc⟩ := mem_inter.mp hp
  have hr := (mem_filter.mp hs).2
  obtain ⟨hpr, hpN, _, _, hsq⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hpr.pos.trans hpN) hpr.pos
  have hn : 0 < Real.log N := Real.log_pos (by exact_mod_cast hr.1.trans hm)
  have hne : ∀ q ∈ (N-p).primeFactors, (q : ℝ) ≠ 0 := fun q hq => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hcard : (N-p).primeFactors.card = (N-p).primeFactorsList.length :=
    List.toFinset_card_of_nodup hsq.nodup_primeFactorsList
  have hsum : (∑ q ∈ (N-p).primeFactors, V04.size N q) < 1 := by
    unfold V04.size
    rw [← sum_div, ← Real.log_prod hne, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hsq, div_lt_one hn]
    exact Real.log_lt_log (by exact_mod_cast Nat.zero_lt_one.trans hr.1) (by exact_mod_cast hm)
  have hpay : (∑ q ∈ (N-p).primeFactors, (y - V04.size N q)) ≤ cost N p :=
    sum_le_sum fun _ _ => le_max_right _ _
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, y] at hpay
  unfold score
  linarith only [hsum, hpay]

/-- Four payments already exhaust the initial credit. -/
theorem four_neg (hp : p ∈ Base57.clean N) (hl : 4 ≤ (N-p).primeFactorsList.length) :
    score N p < 0 := by
  have h : (4 : ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast hl
  linarith only [score_rank hp, h]

theorem candidates_unconditional (hn : threshold ≤ N) :
    Base57.total N ≤ 0.178 * ((Base57.candidates N).card : ℝ) + H N / 10^107 :=
  candidates hn fun _ hp hl => (four_neg hp hl).le

theorem balance_dead_unconditional (hn : threshold ≤ N) :
    Base57.total N ≤ 0.178 * (D b170 N : ℝ) + 0.178 * ((Cut.dead N).card : ℝ) +
      Base57.due N + 0.178 * (H N / 10^107) :=
  balance_dead hn fun _ hp hl => (four_neg hp hl).le

theorem balance_unconditional (hn : threshold ≤ N) :
    Base57.total N ≤ 0.178 * (D b170 N : ℝ) + 0.178 * (Sector.highB N : ℝ) +
      Base57.due N + H N / 10^107 :=
  balance hn fun _ hp hl => (four_neg hp hl).le

end Article169.BG09
