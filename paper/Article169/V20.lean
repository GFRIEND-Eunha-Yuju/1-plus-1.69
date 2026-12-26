import Article169.U04

/-! The signed ledger on complements with few distinct low prime divisors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open scoped Classical

namespace Article169.V20
open Tables Sift Joint U04

/-- Only levels below 16 occur in the ledger's ordinary singleton rows. -/
def low (N m : ℕ) := (marks N m).filter (· < 16)

private theorem no_upper : ∀ i ∈ Finset.Ico 16 24, [i] ∉ rows.map Row.key := by
  decide +kernel

private theorem counts (s : List ℕ) (r : Row) (hr : r ∈ rows) :
    (queries s).count r.key = (queries (s.filter (· < 16))).count r.key := by
  have hu (t : List ℕ) :
      ((t.filter fun i => 16 ≤ i ∧ i < 24).map fun i => [i]).count r.key = 0 := by
    apply List.count_eq_zero.mpr
    intro h
    obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    apply no_upper i (Finset.mem_Ico.mpr (of_decide_eq_true (List.mem_filter.mp hi).2))
    exact List.mem_map.mpr ⟨r, hr, he.symm⟩
  have hz : 0 ∈ s.filter (· < 16) ↔ 0 ∈ s := by simp
  have hf : (s.filter (· < 16)).filter (· < 16) = s.filter (· < 16) := by
    simp [List.filter_filter]
  simp only [queries, hz, hf, List.count_append, hu]

theorem units_low (N m : ℕ) : units (marks N m) = units (low N m) := by
  unfold units low
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  simp only [incidence, counts (marks N m) r hr]

private theorem endpoints : ∀ i ∈ Finset.range 16,
    edges.getD (i+1) 0 ≤ (589 : ℚ) / 2000 := by decide +kernel

theorem level_ge {N q : ℕ} (h : 0.2945 ≤ Real.log q / Real.log N) :
    16 ≤ level N q := by
  unfold level
  rw [← Finset.card_range 16]
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans
    (by decide : 16 < 24)), ?_⟩
  have he := (Rat.cast_le (K := ℝ)).mpr (endpoints i hi)
  push_cast at he
  exact he.trans (le_trans (by norm_num) h)

private theorem low_nil_of_levels {N m : ℕ}
    (h : ∀ q ∈ m.primeFactors, 16 ≤ level N q) :
    low N m = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro i hi
  rw [marks, List.mem_insertionSort] at hi
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
  exact fun hl => (h q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
    (List.mem_dedup.mp hq))).not_gt (of_decide_eq_true hl)

theorem low_nil {N m : ℕ}
    (h : ∀ q ∈ m.primeFactors, 0.2945 ≤ Real.log q / Real.log N) :
    low N m = [] :=
  low_nil_of_levels fun q hq => level_ge (h q hq)

/-- The first debit includes both the ordinary row and the sign-reversed switch. -/
def debits : List ℕ :=
  [148301887, 140377358, 132452830, 121698113, 117735849, 109811321, 101886792,
   96981132, 92830189, 92830189, 90000000, 87169811, 78113208, 70188679, 62264151,
   31698113]

def debit (i : ℕ) : ℝ := (debits.getD i 0 : ℝ) / 10^7

private theorem single_table : ∀ i, i < 16 →
    units [i] = 180000000 - (debits.getD i 0 : ℤ) := by decide +kernel

private theorem empty_table : units [] = 180000000 := by decide +kernel

theorem correction_nil {N p : ℕ} (h : low N (N-p) = []) : correction N p = 0 := by
  have he := combined_eq N p
  rw [combined, units_low, h, empty_table] at he
  norm_num at he
  linarith only [he]

theorem correction_single {N p i : ℕ} (h : low N (N-p) = [i]) :
    correction N p = -debit i := by
  have hi : i ∈ low N (N-p) := by rw [h]; simp
  have he := combined_eq N p
  rw [combined, units_low, h, single_table i (of_decide_eq_true (List.mem_filter.mp hi).2),
    Int.cast_sub, Int.cast_natCast] at he
  unfold debit
  norm_num only [Int.cast_ofNat] at he
  linarith only [he]

theorem W_of_cut {N m : ℕ} (h : cut 0.2945 N m) : W N m = 18 := by
  have hr : rough N m := ⟨h.1, fun q hq => le_trans (by norm_num) (h.2 q hq)⟩
  rw [W, ite_eq_left hr, units_low, low_nil h.2, empty_table]
  norm_num

theorem W_high {N p : ℕ} (hr : rough N (N-p))
    (h : ∀ q ∈ (N-p).primeFactors, 0.41175 ≤ Real.log q / Real.log N) :
    W N (N-p) = 18 :=
  W_of_cut ⟨hr.1, fun q hq => le_trans (by norm_num) (h q hq)⟩

theorem correction_high {N p : ℕ}
    (h : ∀ q ∈ (N-p).primeFactors, 0.2945 ≤ Real.log q / Real.log N) :
    correction N p = 0 :=
  correction_nil (low_nil h)

/-- Arbitrary signed multipliers are allowed on the entire high class. -/
theorem weighted_correction_high (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ)
    (h : ∀ p ∈ s, ∀ q ∈ (N-p).primeFactors, 0.2945 ≤ Real.log q / Real.log N) :
    ∑ p ∈ s, w p * correction N p = 0 :=
  Finset.sum_eq_zero fun p hp => by rw [correction_high (h p hp), mul_zero]

theorem debit_bounds (i : ℕ) : 0 ≤ debit i ∧ debit i ≤ 14.8301887 := by
  have ht : ∀ j, j < 16 → debits.getD j 0 ≤ 148301887 := by decide +kernel
  have hb : debits.getD i 0 ≤ 148301887 := by
    by_cases hi : i < 16
    · exact ht i hi
    rw [List.getD_eq_default debits 0 (show debits.length ≤ i from not_lt.mp hi)]
    decide
  unfold debit
  refine ⟨by positivity, ?_⟩
  have hu : (debits.getD i 0 : ℝ) ≤ 148301887 := by exact_mod_cast hb
  linarith only [hu]

private theorem debit_zero {N q : ℕ} (h : 0.2945 ≤ Real.log q / Real.log N) :
    debit (level N q) = 0 := by
  rw [debit, List.getD_eq_default debits 0 (show debits.length ≤ level N q from level_ge h)]
  simp

/-- Repetitions of q count once, even when the complement has many prime factors. -/
theorem correction_high_complement {N p q : ℕ} (hq : q ∈ (N-p).primeFactors)
    (h : ∀ r ∈ (N-p).primeFactors, r ≠ q → 0.2945 ≤ Real.log r / Real.log N) :
    correction N p = -debit (level N q) := by
  by_cases hl : level N q < 16
  · apply correction_single
    let t := (N-p).primeFactorsList.dedup
    have ht : (t.filter fun r => level N r < 16) = [q] := by
      apply List.Perm.eq_singleton
      apply (List.perm_ext_iff_of_nodup ((List.nodup_dedup _).filter _) (by simp)).mpr
      intro r
      simp only [List.mem_filter, List.mem_dedup, decide_eq_true_eq,
        ← Nat.mem_primeFactors_iff_mem_primeFactorsList, List.mem_singleton]
      exact ⟨fun ⟨hr, he⟩ => by_contra fun hn => (level_ge (h r hr hn)).not_gt he,
        fun he => he.symm ▸ ⟨hq, hl⟩⟩
    have hp := (List.perm_insertionSort (· ≤ ·) (t.map (level N))).filter (· < 16)
    rw [List.filter_map, show ((fun i => decide (i < 16)) ∘ level N) =
      (fun r => decide (level N r < 16)) from rfl, ht] at hp
    exact List.Perm.eq_singleton hp
  · have he : low N (N-p) = [] := by
      apply low_nil_of_levels
      intro r hr
      by_cases hrq : r = q
      · exact hrq.symm ▸ not_lt.mp hl
      exact level_ge (h r hr hrq)
    rw [correction_nil he, debit, List.getD_eq_default debits 0
      (show debits.length ≤ level N q from not_lt.mp hl)]
    simp

theorem W_high_complement {N p q : ℕ} (hr : rough N (N-p)) (hq : q ∈ (N-p).primeFactors)
    (h : ∀ r ∈ (N-p).primeFactors, r ≠ q → 0.2945 ≤ Real.log r / Real.log N) :
    W N (N-p) = 18 - debit (level N q) ∧ 3.1698113 ≤ W N (N-p) := by
  rw [W, ite_eq_left hr]
  change combined N p = _ ∧ _ ≤ combined N p
  rw [combined_eq, correction_high_complement hq h]
  exact ⟨rfl, by linarith only [(debit_bounds (level N q)).2]⟩

/-- With at most two distinct factors and one high factor, the sum has at most one debit. -/
theorem correction_two {N p r : ℕ} (hc : (N-p).primeFactors.card ≤ 2)
    (hr : r ∈ (N-p).primeFactors) (hh : 0.2945 ≤ Real.log r / Real.log N) :
    correction N p = -∑ q ∈ (N-p).primeFactors, debit (level N q) := by
  have ht : ((N-p).primeFactors.erase r).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hr]
    omega
  by_cases he : ((N-p).primeFactors.erase r).Nonempty
  · obtain ⟨q, hq⟩ := he
    have h : ∀ s ∈ (N-p).primeFactors, s ≠ q → 0.2945 ≤ Real.log s / Real.log N := by
      intro s hs hsq
      by_cases hsr : s = r
      · exact hsr.symm ▸ hh
      exact (hsq (Finset.card_le_one.mp ht _ (Finset.mem_erase.mpr ⟨hsr,hs⟩) _ hq)).elim
    have hq' := (Finset.mem_erase.mp hq).2
    rw [correction_high_complement hq' h, Finset.sum_eq_single_of_mem q hq'
      (fun s hs hsq => debit_zero (h s hs hsq))]
  · have h : ∀ s ∈ (N-p).primeFactors, 0.2945 ≤ Real.log s / Real.log N := by
      intro s hs
      have hsr : s = r := by
        by_contra hn
        exact he ⟨s, Finset.mem_erase.mpr ⟨hn, hs⟩⟩
      exact hsr.symm ▸ hh
    rw [correction_nil (low_nil h), Finset.sum_eq_zero (fun s hs => debit_zero (h s hs)), neg_zero]

/-- The ordinary sieve survivors in the pool. -/
def survivors (N : ℕ) := (pool N).filter fun p => rough N (N-p)

/-- The exact cost of singleton bands, grouped by their ledger values. -/
def singleCost (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range 16,
    (((survivors N).filter fun p => low N (N-p) = [i]).card : ℝ) * debit i

def rest (N : ℕ) := (survivors N).filter fun p => 2 ≤ (low N (N-p)).length

theorem split_sum (N : ℕ) (f : ℝ → ℝ) (hz : f 0 = 0)
    (hf : ∀ i, f (-debit i) = debit i) :
    ∑ p ∈ survivors N, f (correction N p) =
      singleCost N + ∑ p ∈ rest N, f (correction N p) := by
  have hs : singleCost N = ∑ p ∈ survivors N,
      ∑ i ∈ Finset.range 16, if low N (N-p) = [i] then debit i else 0 := by
    rw [Finset.sum_comm]
    unfold singleCost
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hs, rest, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  match h : low N (N-p) with
  | [] => simp [correction_nil h, hz]
  | [i] =>
    have hi : i ∈ low N (N-p) := by rw [h]; simp
    have hi' : i < 16 := of_decide_eq_true (List.mem_filter.mp hi).2
    simp [correction_single h, hf, hi']
  | i :: j :: t => simp

/-- Only the residual class requires signed estimates. -/
theorem pooled_iff_split (N : ℕ) (er : ℝ) :
    Pooled N er ↔ (R - 18 * er) * H N + singleCost N ≤
      (survivors N).card * (18 : ℝ) + ∑ p ∈ rest N, correction N p := by
  have hs : (∑ p ∈ pool N, indicator (small N ordinary) (N-p) * (18 + correction N p)) =
      ∑ p ∈ survivors N, (18 + correction N p) := by
    rw [survivors, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    have he : rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N-p := root_iff hp ordinary
    simp only [indicator, ← he, ite_mul, one_mul, zero_mul]
  have h := split_sum N (fun x => -x) neg_zero (fun i => neg_neg _)
  simp only [Finset.sum_neg_distrib] at h
  rw [U04.pooled_iff, hs, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  constructor <;> intro he <;> linarith only [he, h]

/-- Net negative cost after cancelling all positive rows at each surviving prime. -/
def budget (N : ℕ) : ℝ :=
  singleCost N + ∑ p ∈ rest N, max (-(correction N p)) 0

theorem budget_le (N : ℕ) : budget N ≤ ∑ p ∈ survivors N, negativePart N p := by
  have he := split_sum N (fun x => max (-x) 0) (by simp)
    (fun i => by rw [neg_neg, max_eq_left (debit_bounds i).1])
  unfold budget
  rw [← he]
  exact Finset.sum_le_sum fun p _ => (net_deduction N p).1

theorem pooled_of_budget (N : ℕ) (er : ℝ)
    (h : (R - 18 * er) * H N + budget N ≤ (survivors N).card * (18 : ℝ)) :
    Pooled N er := by
  apply (pooled_iff_split N er).mpr
  have he : ∑ p ∈ rest N, -(correction N p) ≤ ∑ p ∈ rest N, max (-(correction N p)) 0 :=
    Finset.sum_le_sum fun p _ => le_max_left _ _
  rw [Finset.sum_neg_distrib] at he
  unfold budget at h
  linarith only [he, h]

end Article169.V20
