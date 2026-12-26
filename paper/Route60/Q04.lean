import Route60.Base60

/-! Isolate the mixed moment at exactly one first-band divisor.
The pair term covers all higher multiplicities even on exceptional points.
Only single-anchor exceptions need the low-label budget. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.BQ04
open Finset Base60
variable {N p : ℕ}

private theorem pair_cover {k : ℕ} (hk : k ≠ 1) :
    (k : ℝ) ≤ 2 * (k.choose 2 : ℝ) := by
  suffices k ≤ 2 * k.choose 2 by exact_mod_cast this
  cases k with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    omega

/-- The second factorial moment removes every multiplicity other than one. -/
theorem isolate (N : ℕ) :
    mixed N ≤ (∑ p ∈ V20.survivors N with a N p = 1, (b N p : ℝ)) + 2 * missed N := by
  rw [mixed, missed, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  by_cases ha : a N p = 1
  · simp [ha]
  rw [ite_eq_right ha, zero_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pair_cover ha) (Nat.cast_nonneg _)

private theorem low_floor (s : List ℕ) (hi : ∀ i ∈ s, i < 16) :
    120 * s.length ≤ (s.map X08.pr).sum + 20 * s.count 0 := by
  induction s with
  | nil => simp
  | cons i s ih =>
    obtain ⟨hlt,ht⟩ := List.forall_mem_cons.mp hi
    specialize ih ht
    rw [List.length_cons, List.map_cons, List.sum_cons]
    by_cases hz : i = 0
    · subst i
      rw [List.count_cons_self, show X08.pr 0 = 100 by rfl]
      omega
    have hpr : 120 ≤ X08.pr i := X08.pr_mono 1 i (by omega) (by omega)
    simp only [List.count_cons, beq_iff_eq, hz, ite_false, add_zero]
    omega

/-- One zero costs 100 and each other low label costs at least 120.
The strict budget of 1149 permits at most eight other hits. -/
theorem side_cap (hp : p ∈ V20.survivors N) (ha : a N p = 1) : b N p ≤ 8 := by
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨hm,pp⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hc := BD16.low_cost (Nat.sub_lt (pp.pos.trans (mem_range.mp hm)) pp.pos) hr
  have hf := low_floor (V20.low N (N-p)) (fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2)
  have hz : (V20.low N (N-p)).count 0 = 1 :=
    (BN01.band_card hp (by decide : 0 < 16)).symm.trans ha
  have hl : h N p ≤ (V20.low N (N-p)).length := List.length_filter_le _ _
  rw [b, ha]
  omega

/-- The exceptional allowance is needed only in the exactly-one sum. -/
theorem clean_one (N : ℕ) :
    (∑ p ∈ V20.survivors N with a N p = 1, (b N p : ℝ)) ≤
      hitsOne N + 8 * ((V20.survivors N \ Base57.clean N).card : ℝ) := by
  have sub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  rw [hitsOne, Base59.single, sum_filter, sum_filter, ← sub_le_iff_le_add']
  unfold a
  rw [← sum_sdiff_eq_sub sub, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  split
  · rename_i ha
    exact_mod_cast side_cap (mem_sdiff.mp hp).1 ha
  · norm_num

theorem keep_sharp (hn : threshold ≤ N) :
    mixed N ≤ hitsOne N + 2 * missed N + 16 * (H N / 10^150) := by
  refine (isolate N).trans ((add_le_add (clean_one N) le_rfl).trans ?_)
  rw [add_right_comm (hitsOne N)]
  exact add_le_add le_rfl (by linarith only [BN09.exceptional_card hn])

theorem keep (hn : threshold ≤ N) :
    mixed N ≤ hitsOne N + 2 * missed N + 121 * (H N / 10^150) := by
  exact (keep_sharp hn).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by norm_num)
      (div_nonneg (P13.hpos (above hn)).le (by norm_num))))

end Article169.BQ04
