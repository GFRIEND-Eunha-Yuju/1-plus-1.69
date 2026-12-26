import Article169

/-! Negative mass at high ranks in the original pooled inequality. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
open scoped Classical
namespace Article169.J07a
open Finset Tables Angle Pricing Joint Pattern Sift Bonferroni

variable {N m q : ℕ}

/-- The strict cost bound survives removal of repeated prime factors. -/
theorem marks_mem (hm : m < N) (hr : rough N m) :
    marks N m ∈ X01.enum X08.pr m.primeFactors.card 1149 0 := by
  refine X01.mem_enum (List.pairwise_insertionSort _ _) (V08.marks_length_eq N m)
    ?_ ?_ X08.pr_mono
  · intro i hi
    rw [marks, List.mem_insertionSort] at hi
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hi
    exact ⟨Nat.zero_le _, X08.level_lt N r⟩
  · rw [marks, ((List.perm_insertionSort (· ≤ ·) _).map X08.pr).sum_eq, List.map_map]
    exact lt_of_le_of_lt (((List.dedup_sublist m.primeFactorsList).map
      (X08.pr ∘ level N)).sum_le_sum fun _ _ => Nat.zero_le _) (X08.rough_budget hm hr)

/-- The two largest scores at rank ten have exceptional mark lists. -/
def credit10 (s : List ℕ) : ℕ :=
  if s == [0,0,0,0,0,0,0,0,0,1] then 510418868
  else if s == [0,0,0,0,0,0,0,0,1,1] then 561690570
  else 962543399

theorem credit10_min (s : List ℕ) : 510418868 ≤ credit10 s := by
  unfold credit10
  split_ifs <;> decide

set_option maxHeartbeats 50000000 in
private theorem check10 :
    (X01.enum X08.pr 10 1149 0).all (fun s =>
      decide (-4480270755 ≤ score s ∧ score s ≤ -(credit10 s : ℤ))) = true := by
  rw [show X01.enum X08.pr 10 1149 0 = dataCheck1000 by decide +kernel]
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem check11 :
    (X01.enum X08.pr 11 1149 0).all (fun s => decide (score s ≤ -432158492)) = true := by
  decide +kernel

/-- A two-sided bound for all rough remainders with ten distinct prime divisors. -/
theorem rank10_range (hm : m < N) (hr : rough N m) (h : m.primeFactors.card = 10) :
    -448.0270755 ≤ W N m ∧ W N m ≤ -(credit10 (marks N m) : ℝ) / 10^7 := by
  have hs := marks_mem hm hr
  rw [h] at hs
  have hi := of_decide_eq_true (List.all_eq_true.mp check10 _ hs)
  rw [score_eq] at hi
  have h₁ : -(4480270755 : ℝ) ≤ (units (marks N m) : ℝ) := by exact_mod_cast hi.1
  have h₂ : (units (marks N m) : ℝ) ≤ -(credit10 (marks N m) : ℝ) := by
    exact_mod_cast hi.2
  rw [W, ite_eq_left hr]
  constructor <;> linarith only [h₁,h₂]

theorem rank10_upper (hm : m < N) (hr : rough N m) (h : m.primeFactors.card = 10) :
    W N m ≤ -51.0418868 := by
  have hb : (510418868 : ℝ) ≤ credit10 (marks N m) := by exact_mod_cast credit10_min _
  linarith only [(rank10_range hm hr h).2, hb]

/-- The finite list bound is tight as a statement about enumerated patterns. -/
theorem pattern10_max :
    IsGreatest (score '' {s | s ∈ X01.enum X08.pr 10 1149 0}) (-510418868) := by
  constructor
  · exact ⟨[0,0,0,0,0,0,0,0,0,1], by
      change [0,0,0,0,0,0,0,0,0,1] ∈ X01.enum X08.pr 10 1149 0
      decide +kernel, by decide +kernel⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp sign10 _ hs)

/-- Outside the two exceptional lists the available margin is substantially larger. -/
theorem rank10_other (hm : m < N) (hr : rough N m) (h : m.primeFactors.card = 10)
    (h₁ : marks N m ≠ [0,0,0,0,0,0,0,0,0,1])
    (h₂ : marks N m ≠ [0,0,0,0,0,0,0,0,1,1]) :
    W N m ≤ -96.2543399 := by
  have he : credit10 (marks N m) = 962543399 := by simp [credit10,h₁,h₂]
  refine (rank10_range hm hr h).2.trans ?_
  rw [he]
  norm_num

theorem live_rank10 (hp : q ∈ live N) (h : (N-q).primeFactorsList.length = 10) :
    W N (N-q) ≤ -51.0418868 := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hp
  obtain ⟨hq,hqN,_⟩ := Exceptions.conditions hc hr
  apply rank10_upper (Nat.sub_lt (hq.pos.trans hqN) hq.pos) hr
  rw [← V08.marks_length_eq N, (X08.budget hp).1, h]

/-- The raw signed sum retains a deficit even when the entire positive part vanishes. -/
theorem rank10_sums (N : ℕ) :
    let t := (live N).filter fun q => (N-q).primeFactorsList.length = 10
    (∑ q ∈ t, max (W N (N-q)) 0) = 0 ∧
      (∑ q ∈ t, W N (N-q)) ≤ -51.0418868 * (t.card : ℝ) := by
  intro t
  have hu : ∀ q ∈ t, W N (N-q) ≤ -51.0418868 :=
    fun _ h => live_rank10 (mem_filter.mp h).1 (mem_filter.mp h).2
  refine ⟨sum_eq_zero fun q h => max_eq_right ((hu q h).trans (by norm_num)), ?_⟩
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum hu

/-- A negative total charge is harmless up to the uniform rank-ten margin. -/
theorem reduced10_zero (N : ℕ) (d : ℕ → ℕ → ℝ)
    (hd : ∀ q ∈ live N, (N-q).primeFactorsList.length = 10 → -51.0418868 ≤ pay d (N-q)) :
    reduced N d 10 = 0 := by
  refine sum_eq_zero fun q hq => ?_
  obtain ⟨hp, hi⟩ := mem_filter.mp hq
  exact max_eq_right (sub_nonpos.mpr ((live_rank10 hp hi).trans (hd q hp hi)))

/-- Both terms of the original rank-ten comparison vanish before the error allowance. -/
theorem group10_iff (N : ℕ) (e : ℝ) :
    reduced N (charge N) 10 ≤ (p 10 + 16/25*e) * H N ↔ 0 ≤ e * H N := by
  have hz : p 10 = 0 := by norm_num [p, numerators]
  rw [Five.vanish N (by decide) (by decide), hz]
  constructor <;> intro h <;> linarith only [h]

/-- Exact reduction of the original groups, including the sign forced by rank ten. -/
theorem groups_iff (N : ℕ) (e : ℝ) : Groups N e ↔
    0 ≤ e * H N ∧
    (∀ i : ℕ, 3 ≤ i → i < 8 → reduced N (charge N) i ≤ (p i + 16/25*e) * H N) ∧
    (∀ i : ℕ, i < 19 → (∑ q ∈ live N, charge N i (N-q)) ≤ (a i + 16/25*e) * H N) := by
  constructor
  · exact fun h => ⟨(group10_iff N e).mp (h.1 10 (by decide) (by decide)),
      fun i hi hu => h.1 i hi (by omega), h.2⟩
  rintro ⟨he,hr,ha⟩
  refine ⟨fun i hi hu => ?_,ha⟩
  by_cases h : i < 8
  · exact hr i hi h
  have hn : numerators.getD i 0 = 0 := by
    have h0 : ∀ j : Fin 12, 8 ≤ j.val → numerators.getD j.val 0 = 0 := by decide +kernel
    exact h0 ⟨i,hu⟩ (Nat.le_of_not_gt h)
  rw [Five.vanish N (by omega) (by omega), p, hn, Nat.cast_zero, zero_div]
  linarith only [he]

/-- Certified amounts recoverable from the signed weight. Rank here counts distinct primes. -/
def rebate (N m : ℕ) : ℝ :=
  if rough N m then
    if m.primeFactors.card = 8 then 2.3037739
    else if m.primeFactors.card = 9 then 8.3617927
    else if m.primeFactors.card = 10 then (credit10 (marks N m) : ℝ) / 10^7
    else if m.primeFactors.card = 11 then 43.2158492
    else 0
  else 0

theorem rebate_nonneg (N m : ℕ) : 0 ≤ rebate N m := by
  unfold rebate
  split_ifs <;> positivity

/-- Each rebate is paid entirely from the negative part, even outside the clean set. -/
theorem rebate_le (hm : m < N) : rebate N m ≤ max (-W N m) 0 := by
  by_cases hr : rough N m
  · have hs := marks_mem hm hr
    rw [rebate, ite_eq_left hr]
    by_cases h8 : m.primeFactors.card = 8
    · rw [ite_eq_left h8, W, ite_eq_left hr]
      rw [h8] at hs
      have hi := of_decide_eq_true (List.all_eq_true.mp sign8 _ hs)
      rw [score_eq] at hi
      have hu : (units (marks N m) : ℝ) ≤ -23037739 := by exact_mod_cast hi
      exact le_max_of_le_left (by linarith only [hu])
    rw [ite_eq_right h8]
    by_cases h9 : m.primeFactors.card = 9
    · rw [ite_eq_left h9, W, ite_eq_left hr]
      rw [h9] at hs
      have hi := of_decide_eq_true (List.all_eq_true.mp sign9 _ hs)
      rw [score_eq] at hi
      have hu : (units (marks N m) : ℝ) ≤ -83617927 := by exact_mod_cast hi
      exact le_max_of_le_left (by linarith only [hu])
    rw [ite_eq_right h9]
    by_cases h10 : m.primeFactors.card = 10
    · rw [ite_eq_left h10]
      exact le_max_of_le_left (by linarith only [(rank10_range hm hr h10).2])
    rw [ite_eq_right h10]
    by_cases h11 : m.primeFactors.card = 11
    · rw [ite_eq_left h11, W, ite_eq_left hr]
      rw [h11] at hs
      have hi := of_decide_eq_true (List.all_eq_true.mp check11 _ hs)
      rw [score_eq] at hi
      have hu : (units (marks N m) : ℝ) ≤ -432158492 := by exact_mod_cast hi
      exact le_max_of_le_left (by linarith only [hu])
    rw [ite_eq_right h11]
    exact le_max_right _ _
  · rw [rebate, ite_eq_right hr]
    exact le_max_right _ _

def credit (N : ℕ) : ℝ := ∑ q ∈ pool N, rebate N (N-q)

theorem credit_nonneg (N : ℕ) : 0 ≤ credit N :=
  sum_nonneg fun _ _ => rebate_nonneg _ _

/-- A cardinality-only lower bound, discarding all contributions at the other ranks. -/
theorem credit_rank10 (N : ℕ) :
    51.0418868 * ((live N).filter (fun q => (N-q).primeFactorsList.length = 10)).card ≤
      credit N := by
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  have sub : (live N).filter (fun q => (N-q).primeFactorsList.length = 10) ⊆ pool N := by
    intro q hq
    obtain ⟨hc,hr,_⟩ := mem_filter.mp (mem_filter.mp hq).1
    exact mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hr.1, (Exceptions.conditions hc hr).2.2.1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun q => rebate N (N-q))
    sub (fun _ _ _ => rebate_nonneg _ _))
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hp,hi⟩ := mem_filter.mp hq
  have he : (N-q).primeFactors.card = 10 := by
    rw [← V08.marks_length_eq N, (X08.budget hp).1, hi]
  have hb : (510418868 : ℝ) ≤ credit10 (marks N (N-q)) := by exact_mod_cast credit10_min _
  rw [rebate, ite_eq_left (mem_filter.mp hp).2.1, he, ite_eq_right (by decide : ¬ (10:ℕ) = 8),
    ite_eq_right (by decide : ¬ (10:ℕ) = 9), ite_eq_left rfl]
  linarith only [hb]

/-- The original pooled sum, with the rebate restored, is bounded by the positive mass. -/
theorem pooled_le_positive (N : ℕ) :
    sumAP N (small N ordinary) (combined N) + credit N ≤
      ∑ q ∈ primes N, max (W N (N-q)) 0 := by
  rw [on_pool, credit, ← sum_add_distrib]
  have sub : pool N ⊆ primes N := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f := fun q => max (W N (N-q)) 0) sub (fun _ _ _ => le_max_right _ _))
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hqN,hpr⟩ := mem_filter.mp (sub hq)
  have hm := Nat.sub_lt (hpr.pos.trans (mem_range.mp hqN)) hpr.pos
  refine le_trans (add_le_add_right (rebate_le hm) (W N (N-q))) ?_
  rcases le_total (W N (N-q)) 0 with h | h
  · rw [max_eq_left (neg_nonneg.mpr h), add_neg_cancel, max_eq_right h]
  · rw [max_eq_right (neg_nonpos.mpr h), add_zero, max_eq_left h]

/-- No cleaning error or size assumption is needed for the pooled comparison. -/
theorem pooled_upper (N : ℕ) :
    (sumAP N (small N ordinary) (combined N) + credit N - loss N (W N)) / 18 -
      B b170 N ≤ (D b170 N : ℝ) := by
  have h := signed_to_count N (fun m => max (W N m) 0) (fun m hm =>
    max_le (cap N m hm) (by norm_num))
  simp only [signed, loss, max_assoc, max_self] at h
  unfold loss
  linarith only [pooled_le_positive N,h]

theorem finite_joint_credit (N k : ℕ) :
    (lower N ordinary k (combined N) + credit N - loss N (W N)) / 18 -
      B b170 N ≤ (D b170 N : ℝ) := by
  linarith only [pooled_upper N, lower_le N ordinary k (combined N)]

/-- Necessary bound on the original pooled main term for any signed error. -/
theorem pooled_bound {er : ℝ} (hr : Pooled N er) :
    (R - 18*er) * H N + credit N ≤
      18 * ((D b170 N : ℝ) + B b170 N) + loss N (W N) := by
  obtain ⟨k,hk⟩ := hr
  linarith only [hk,finite_joint_credit N k]

/-- Keep both the high-rank negative mass and the unused tariff allowance. -/
theorem groups_bound (hn : threshold ≤ N) {er ea eb : ℝ}
    (hr : Pooled N er) (ha : Groups N ea) (hb : Upper N eb) :
    ((R-P-A)/18 - badCost - (er + 64/75*ea + eb + 181/(18*10^100))) * H N +
      (credit N + V17.saving N) / 18 ≤ (D b170 N : ℝ) := by
  have ht := Five.total_bound hn
  unfold Five.total at ht
  linarith only [pooled_bound hr, ht, Balance.rank_allowance hn ha,
    Balance.fee_allowance hn ha, Pricing.to_upper hn hb, (OffDiagonal.sandwich hn).2]

theorem count_groups (hn : threshold ≤ N) {er ea eb : ℝ}
    (hr : Pooled N er) (ha : Groups N ea) (hb : Upper N eb)
    (hf : er + 64/75*ea + eb + 181/(18*10^100) ≤ 1/25000) :
    (3439258:ℝ)/10^12 * H N + (credit N + V17.saving N) / 18 < (D b170 N : ℝ) := by
  have hp := P13.hpos (above hn)
  linarith only [groups_bound hn hr ha hb, mul_le_mul_of_nonneg_right hf hp.le,
    mul_lt_mul_of_pos_right margin.1 hp]

/-- The original numerical conclusion with an explicit gain per live rank-ten term. -/
theorem count_groups_rank10 (hn : threshold ≤ N) {er ea eb : ℝ}
    (hr : Pooled N er) (ha : Groups N ea) (hb : Upper N eb)
    (hf : er + 64/75*ea + eb + 181/(18*10^100) ≤ 1/25000) :
    (3439258:ℝ)/10^12 * H N +
      (51.0418868/18) * ((live N).filter (fun q => (N-q).primeFactorsList.length = 10)).card <
      (D b170 N : ℝ) := by
  refine lt_of_le_of_lt (add_le_add le_rfl ?_) (count_groups hn hr ha hb hf)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    ((credit_rank10 N).trans (le_add_of_nonneg_right (V17.saving_nonneg N))) (by norm_num)

end Article169.J07a
