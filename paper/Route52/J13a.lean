import Article169

/-! The switch key [2001] records a single event. On the ordinary sifted pool
it detects exactly the complements removed by raising the cutoff to 0.105. -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.J13a
open Finset Tables Sift

/-- The special key occurs once even if several distinct primes have label zero. -/
theorem query_count (s : List ℕ) :
    (queries s).count [2001] = if 0 ∈ s then 1 else 0 := by
  let t := s.filter (· < 16)
  have hf : ([1,2,3,4].flatMap (fun n => t.sublistsLen n)).count [2001] = 0 := by
    apply List.count_eq_zero.mpr
    intro h
    obtain ⟨_, _, hx⟩ := List.mem_flatMap.mp h
    have hx' : 2001 ∈ t := (List.mem_sublistsLen.mp hx).1.subset (by simp)
    simp [t] at hx'
  have hc : ((t.map coarse).sublistsLen 2).count [2001] = 0 := by
    apply List.count_eq_zero.mpr
    intro h
    have := (List.mem_sublistsLen.mp h).2
    simp at this
  have hu : ((s.filter fun i => 16 ≤ i ∧ i < 24).map fun i => [i]).count [2001] = 0 := by
    apply List.count_eq_zero.mpr
    simp
  dsimp only [t] at hf hc
  simp only [queries, List.count_append, hf, hc, hu, Nat.add_zero]
  split <;> simp

def event (N p : ℕ) : ℝ := (queries (marks N (N-p))).count [2001]

theorem event_eq (N p : ℕ) :
    event N p = if 0 ∈ marks N (N-p) then 1 else 0 := by
  simp only [event, query_count]
  split <;> simp

theorem shifted_eq : shifted = 0.105 := by norm_num [shifted]

/-- On a pool element the switch is the difference of the two sieve indicators. -/
theorem indicator_event {N p : ℕ} (hp : p ∈ pool N) :
    indicator (small N ordinary) (N-p) * event N p =
      indicator (small N ordinary) (N-p) - indicator (small N shifted) (N-p) := by
  have ho : rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N-p := root_iff hp ordinary
  have hs : Q01.roughNext N (N-p) ↔ ∀ q ∈ small N shifted, ¬q ∣ N-p := root_iff hp shifted
  simp only [indicator, ← ho, ← hs, Q01.roughNext_iff, event_eq]
  by_cases hr : rough N (N-p) <;> by_cases hz : 0 ∈ marks N (N-p) <;> simp [hr, hz]

/-- The identity also holds for an arbitrary signed weight on the original pool. -/
theorem weighted_event (N : ℕ) (w : ℕ → ℝ) :
    sumAP N (small N ordinary) (fun p => event N p * w p) =
      sumAP N (small N ordinary) w - sumAP N (small N shifted) w := by
  simp only [expand _ _ _ (is_prime N ordinary), expand _ _ _ (is_prime N shifted),
    ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_assoc, indicator_event hp, sub_mul]

/-- Exact unsigned loss, with unit weights at both cutoffs. -/
theorem event_loss (N : ℕ) :
    sumAP N (small N ordinary)
      (fun p => ((queries (marks N (N-p))).count [2001] : ℝ)) =
      sumAP N (small N ordinary) (fun _ => 1) -
        sumAP N (small N 0.105) (fun _ => 1) := by
  simpa only [event, mul_one, shifted_eq] using weighted_event N (fun _ => 1)

/-- Each lost complement contributes one to the cardinality. -/
theorem loss_card (N : ℕ) :
    sumAP N (small N ordinary) (fun _ => 1) - sumAP N (small N shifted) (fun _ => 1) =
      (((V20.survivors N).filter fun p => 0 ∈ marks N (N-p)).card : ℝ) := by
  rw [← weighted_event, expand _ _ _ (is_prime N ordinary), ← sum_boole,
    V20.survivors, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have ho : rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N-p := root_iff hp ordinary
  simp only [indicator, ← ho, event_eq, ite_mul, one_mul, zero_mul, mul_one]

private theorem event_scale (N : ℕ) (a : ℝ) :
    sumAP N (small N ordinary) (fun p => a * event N p) =
      a * (sumAP N (small N ordinary) (fun _ => 1) -
        sumAP N (small N shifted) (fun _ => 1)) := by
  rw [← weighted_event, expand _ _ _ (is_prime N ordinary),
    expand _ _ _ (is_prime N ordinary), mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The incidence in the signed row is minus the event, before sifting. -/
theorem switch_weight (N p : ℕ) (r : Row) (hk : r.key = [2001]) (hs : r.sign = 1) :
    weight N r p = -event N p := by
  simp [weight, incidence, hk, hs, event]

/-- The negative switch row is the shifted unit mass minus the ordinary unit mass. -/
theorem switch_sumAP (N : ℕ) (r : Row) (hk : r.key = [2001]) (hs : r.sign = 1) :
    sumAP N (small N ordinary) (weight N r) =
      sumAP N (small N shifted) (fun _ => 1) -
        sumAP N (small N ordinary) (fun _ => 1) := by
  rw [show weight N r = fun p => (-1) * event N p by
    funext p; rw [switch_weight N p r hk hs, neg_one_mul], event_scale]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem switch_data : ∀ r ∈ rows, r.key = [2001] →
    r.sign = 1 ∧ r.amp = 53207547 := by decide +kernel

/-- The signed debit charges 5.3207547 at the ordinary cutoff and returns
the same amount on complements that survive the shifted cutoff. -/
theorem charge_refund (N : ℕ) (r : Row) (hr : r ∈ rows) (hk : r.key = [2001]) :
    sumAP N (small N ordinary) (fun p => U04.rowCharge N p r) =
      5.3207547 * sumAP N (small N 0.105) (fun _ => 1) -
      5.3207547 * sumAP N (small N ordinary) (fun _ => 1) := by
  obtain ⟨hs,ha⟩ := switch_data r hr hk
  have h : (fun p => U04.rowCharge N p r) = fun p => -5.3207547 * event N p := by
    funext p
    rw [U04.rowCharge, ha, switch_weight N p r hk hs]
    push_cast
    ring
  rw [h, event_scale, shifted_eq]
  ring

/-- The other 189 rows retain their original signs and query counts. -/
def remaining (N p : ℕ) : ℝ :=
  ((rows.filter fun r => decide (Budget.active false r)).map (U04.rowCharge N p)).sum

private theorem partition_rows (xs : List Row) (f : Row → ℝ) :
    (xs.map f).sum =
      ((xs.filter fun r => !decide (Budget.active false r)).map f).sum +
      ((xs.filter fun r => decide (Budget.active false r)).map f).sum := by
  induction xs with
  | nil => simp
  | cons r rs ih =>
    cases h : decide (Budget.active false r) <;>
      simp only [List.filter_cons, h, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, List.sum_cons, ih] <;> ring

private theorem scale_rows (N p : ℕ) (xs : List Row) :
    (((xs.map fun r => (r.amp : ℤ) * incidence (queries (marks N (N-p))) r).sum : ℤ) : ℝ) /
      10^7 = (xs.map (U04.rowCharge N p)).sum := by
  induction xs with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih, Int.cast_mul, Int.cast_natCast]
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem special_rows :
    (rows.filter fun r => !decide (Budget.active false r)) =
      [⟨[], 1, 180000000, 903154464659726230, 903154464659726230⟩,
       ⟨[2001], 1, 53207547, -154737618600879971, -154737618600879971⟩] := by
  rfl

/-- Pointwise separation of the two cutoff rows from the remaining ledger. -/
theorem combined_eq (N p : ℕ) :
    Joint.combined N p = 18 - 5.3207547 * event N p + remaining N p := by
  unfold Joint.combined units remaining
  rw [scale_rows, partition_rows, special_rows]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  congr 1
  norm_num [U04.rowCharge, weight, incidence, Q07.query_empty_count, event]
  ring

/-- The switch leaves two positive coefficients on unit masses. -/
theorem combined_sumAP (N : ℕ) :
    sumAP N (small N ordinary) (Joint.combined N) =
      12.6792453 * sumAP N (small N ordinary) (fun _ => 1) +
      5.3207547 * sumAP N (small N shifted) (fun _ => 1) +
      sumAP N (small N ordinary) (remaining N) := by
  simp only [expand _ _ _ (is_prime N ordinary), expand _ _ _ (is_prime N shifted),
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [combined_eq]
  linear_combination -5.3207547 * indicator_event hp

/-- Exact reduction of the original pooled inequality with no bound on either count. -/
theorem pooled_iff (N : ℕ) (er : ℝ) :
    Joint.Pooled N er ↔
      (R - 18 * er) * H N ≤
        12.6792453 * sumAP N (small N ordinary) (fun _ => 1) +
        5.3207547 * sumAP N (small N 0.105) (fun _ => 1) +
        sumAP N (small N ordinary) (remaining N) := by
  rw [Joint.pooled_iff N er 0, ← euler, combined_sumAP, shifted_eq]

/-- A per-prime charge would count these extra distinct band-zero primes. -/
def extra (N p : ℕ) : ℝ := ((marks N (N-p)).count 0 - 1 : ℕ)

theorem extra_eq (N p : ℕ) :
    extra N p = (((N-p).primeFactors.filter fun q => level N q = 0).card - 1 : ℕ) := by
  rw [extra, Q04.count_marks]

theorem event_add_extra (N p : ℕ) :
    event N p + extra N p = ((queries (marks N (N-p))).count [0] : ℝ) := by
  rw [Q04.count_queries_singleton _ _ (by decide), event_eq, extra]
  by_cases h : 0 ∈ marks N (N-p)
  · have hc : 1 ≤ (marks N (N-p)).count 0 := List.count_pos_iff.mpr h
    rw [ite_eq_left h, Nat.cast_sub hc, Nat.cast_one]
    ring
  · rw [ite_eq_right h, List.count_eq_zero.mpr h]
    simp

/-- Compared with charging every band-zero prime, the exact switch refunds
one charge for each additional distinct prime. -/
theorem multiplicity_refund (N : ℕ) :
    sumAP N (small N ordinary) (fun p => ((queries (marks N (N-p))).count [0] : ℝ)) -
      (sumAP N (small N ordinary) (fun _ => 1) - sumAP N (small N shifted) (fun _ => 1)) =
        sumAP N (small N ordinary) (extra N) := by
  rw [← weighted_event]
  simp only [expand _ _ _ (is_prime N ordinary), ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← event_add_extra]
  ring

theorem refund_nonneg (N : ℕ) :
    0 ≤ sumAP N (small N ordinary) (extra N) := by
  rw [expand _ _ _ (is_prime N ordinary)]
  refine sum_nonneg fun p _ => ?_
  unfold indicator extra
  split <;> positivity

private theorem nested (N : ℕ) : small N ordinary ⊆ small N shifted := by
  intro q hq
  obtain ⟨hp,hl,hd⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hp,hl.trans (by norm_num [ordinary, shifted]),hd⟩

private theorem same_prefix {N q : ℕ} (hq : q ∈ small N ordinary) :
    (small N shifted).filter (· < q) = (small N ordinary).filter (· < q) := by
  have hN : (1 : ℝ) < N := by
    exact_mod_cast (is_prime N ordinary q hq).one_lt.trans
      (mem_range.mp (mem_filter.mp (mem_filter.mp hq).1).1)
  refine Subset.antisymm (fun r hr => ?_) (filter_subset_filter _ (nested N))
  obtain ⟨hs,hrq⟩ := mem_filter.mp hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (is_prime N shifted r hs).pos
  have hl := div_le_div_of_nonneg_right (Real.log_le_log hr0 (Nat.cast_le.mpr hrq.le))
    (Real.log_nonneg hN.le)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hs).1,
    hl.trans_lt (mem_filter.mp hq).2.1, (mem_filter.mp hs).2.2⟩, hrq⟩

/-- A disjoint alternative to charging every band-zero divisor. Only the least
divisor in the added interval receives the lost weight. -/
theorem event_firstLoss (N : ℕ) (w : ℕ → ℝ) :
    sumAP N (small N ordinary) (fun p => event N p * w p) =
      ∑ q ∈ small N shifted \ small N ordinary, U07.firstLoss N (small N shifted) w q := by
  have h : (∑ q ∈ small N ordinary, U07.firstLoss N (small N shifted) w q) =
      ∑ q ∈ small N ordinary, U07.firstLoss N (small N ordinary) w q := by
    refine sum_congr rfl fun q hq => ?_
    rw [U07.firstLoss, same_prefix hq, U07.firstLoss]
  rw [weighted_event, U07.buchstab _ _ _ (is_prime N ordinary),
    U07.buchstab _ _ _ (is_prime N shifted), sum_sdiff_eq_sub (nested N), h]
  ring

end Article169.J13a
