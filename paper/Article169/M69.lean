import Article169.M50

/-! A uniform upper bound for the angular contribution on the early sieve. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 50000000
open scoped Classical
namespace Article169.M69
open Finset Tables Angle Pricing Sift

/-- The alphabet is truncated by the strict cost test in the existing enumerator. -/
private def words (b n : ℕ) := X01.enum (fun i => if i < b then 0 else 1) n 1 0

private theorem mem_words {s : List ℕ} {b n : ℕ} (hb : b ≤ 25)
    (hs : s.Pairwise (· ≤ ·)) (hlen : s.length = n) (h : ∀ i ∈ s, i < b) :
    s ∈ words b n := by
  refine X01.mem_enum hs hlen (fun i hi => ⟨Nat.zero_le _,(h i hi).trans_le hb⟩) ?_ ?_
  · have hz : (s.map (fun i => if i < b then 0 else (1 : ℕ))).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact ite_eq_left (h i hi)
    exact hz.trans_lt Nat.zero_lt_one
  · intro i j hij _
    split_ifs <;> omega

private def bin (i : ℕ) :=
  if i = 0 then 0 else if i < 3 then 1 else if i < 5 then 2 else if i < 7 then 3 else 4

/-- Upper coefficients in ledger units. Pair entries include the coarse pair row.
Missing entries contribute at most zero. -/
private def upper : List ℕ → ℤ
  | [0] => -95094340
  | [1] => -132452830
  | [2] => -117735849
  | [3] => -101886792
  | [4] => -31698113
  | [0,0] => 63396226
  | [0,1] => 108679245
  | [0,2] => 90000000
  | [0,3] => 78113208
  | [0,4] => 65283019
  | [1,1] => 100754717
  | [1,2] => 82075471
  | [1,3] => 70188679
  | [1,4] => 57358491
  | [2,2] => 63396226
  | [2,3] => 51509434
  | [2,4] => 38679245
  | [3,3] => 39622642
  | [3,4] => 26792453
  | [4,4] => 13962264
  | [0,0,0] => -31698113
  | [0,0,1] => -69056604
  | [0,0,2] => -54339623
  | [0,0,3] => -38490566
  | [0,1,1] => -53207547
  | [0,1,2] => -39056604
  | [0,1,3] => -28773585
  | [0,2,2] => -28113208
  | [0,2,3] => -15849057
  | [1,1,1] => -38490566
  | [1,1,2] => -30566038
  | [1,1,3] => -12735849
  | [1,2,2] => -10188679
  | _ => 0

private def part (f : List ℕ → ℤ) (s : List ℕ) (n : ℕ) := ((s.sublistsLen n).map f).sum

private def fourth (k : List ℕ) : ℤ := if k == [0,0,0,1] then 30150000 else 0

/-- Keep the switch debit exactly once, even with several zero labels. -/
private def basePrice (s : List ℕ) : ℤ := 180000000 + if 0 ∈ s then -53207547 else 0

private def envelope (s : List ℕ) : ℤ :=
  basePrice s + part upper s 1 + part upper s 2 + part upper s 3 + part fourth s 4

private def coeff (k : List ℕ) : ℤ :=
  (rows.map fun r => (r.amp : ℤ) * incidence [k] r).sum

private theorem transpose (ks : List (List ℕ)) :
    (rows.map fun r => (r.amp : ℤ) * incidence ks r).sum = (ks.map coeff).sum := by
  induction ks with
  | nil => simp [incidence]
  | cons k ks ih =>
    rw [List.map_cons, List.sum_cons, ← ih, coeff, ← List.sum_map_add]
    apply congrArg List.sum
    refine List.map_congr_left fun r _ => ?_
    simp only [incidence, List.count_cons, List.count_nil, zero_add, Nat.cast_add, mul_add]
    exact add_comm _ _

private theorem sub_map (s : List ℕ) (f : ℕ → ℕ) (n : ℕ) :
    (s.map f).sublistsLen n = (s.sublistsLen n).map (List.map f) := by
  induction s generalizing n with
  | nil => cases n <;> simp
  | cons a s ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.map_cons, List.sublistsLen_succ_cons, ih, List.map_append,
        List.map_map, Function.comp_def]

private def pair (k : List ℕ) := coeff k + coeff (k.map coarse)

private theorem regroup (s : List ℕ) (hs : ∀ i ∈ s, i < 16) :
    units s ≤ basePrice (s.map bin) + part coeff s 1 + part pair s 2 + part coeff s 3 +
      part coeff s 4 := by
  have hf : s.filter (· < 16) = s := List.filter_eq_self.mpr fun _ h => decide_eq_true (hs _ h)
  have hu : (s.filter fun i => 16 ≤ i ∧ i < 24) = [] := by
    refine List.filter_eq_nil_iff.mpr fun i hi h => ?_
    exact (hs i hi).not_ge (of_decide_eq_true h).1
  have he : coeff [] = 180000000 := by decide +kernel
  have hm : 0 ∈ s.map bin ↔ 0 ∈ s := by
    constructor
    · intro h
      obtain ⟨i,hi,heq⟩ := List.mem_map.mp h
      have h0 : i = 0 := by
        unfold bin at heq
        split_ifs at heq
        omega
      exact h0 ▸ hi
    · exact fun h => List.mem_map.mpr ⟨0,h,rfl⟩
  have hz : ((if 0 ∈ s then [[2001]] else [] : List (List ℕ)).map coeff).sum =
      if 0 ∈ s then -53207547 else 0 := by
    split <;> decide +kernel
  rw [units, transpose, basePrice]
  simp only [hm, queries, hf, hu, List.flatMap_cons, List.flatMap_nil, List.map_append,
    List.sum_append, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, he, sub_map,
    List.map_map, Function.comp_def, part]
  unfold pair
  rw [List.sum_map_add]
  linarith only [hz]

private theorem fourth_le (k : List ℕ) (hk : k.length = 4) :
    coeff k ≤ fourth (k.map bin) := by
  by_cases he : k = [0,0,0,1]
  · subst k
    decide +kernel
  have h : ∀ r ∈ rows, r.key.length = 4 → r.key = [0,0,0,1] := by decide +kernel
  have hz : coeff k = 0 := by
    unfold coeff
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    have hn : r.key ≠ k := fun e => he (e.symm.trans (h r hr (e ▸ hk)))
    simp [incidence, Ne.symm hn]
  rw [hz, fourth]
  split <;> norm_num

private theorem part_le {s : List ℕ} (hs : s.Pairwise (· ≤ ·)) (hb : ∀ i ∈ s, i < 16)
    (n : ℕ) (f g : List ℕ → ℤ)
    (h : ∀ k ∈ words 16 n, f k ≤ g (k.map bin)) :
    part f s n ≤ part g (s.map bin) n := by
  rw [part, part, sub_map, List.map_map]
  refine List.sum_le_sum fun k hk => ?_
  obtain ⟨hl,hn⟩ := List.mem_sublistsLen.mp hk
  exact h k (mem_words (by decide) (hs.sublist hl) hn (fun i hi => hb i (hl.subset hi)))

theorem live_le_early (N : ℕ) : ((live N).card : ℝ) ≤ Early.total N := by
  let s := (small N ordinary).filter (· < Early.cutoff N)
  have sub : live N ⊆ pool N := by
    intro q hq
    obtain ⟨hc,hr,_⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_sdiff.mp hc).1,hr.1,(Exceptions.conditions hc hr).2.2.1⟩
  rw [Early.total, expand _ _ _ (fun r hr => is_prime N ordinary r (mem_filter.mp hr).1)]
  simp only [mul_one]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => ?_))
  · have e : (∑ q ∈ live N, indicator s (N-q)) = ∑ _q ∈ live N, (1 : ℝ) := by
      refine sum_congr rfl fun q hq => ?_
      have hr := (root_iff (sub hq) ordinary).mp (mem_filter.mp hq).2.1
      exact ite_eq_left (fun r h => hr r (mem_filter.mp h).1)
    change _ ≤ ∑ q ∈ live N, indicator s (N-q)
    rw [e, sum_const, nsmul_eq_mul, mul_one]
  · unfold indicator
    split <;> norm_num

private def lookup (k : List ℕ) : List Row → ℤ
  | [] => 0
  | r :: rs => if k == r.key then (r.amp : ℤ) * incidence [k] r + lookup k rs
    else lookup k rs

private theorem lookup_eq (k : List ℕ) : lookup k rows = coeff k := by
  unfold coeff
  generalize rows = rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [lookup, List.map_cons, List.sum_cons, ih]
    split
    · rfl
    · rename_i h
      have hn := of_decide_eq_false (show decide (k = r.key) = false by simpa using h)
      simp [incidence, hn]

private theorem check₁ : ∀ k ∈ words 16 1, coeff k ≤ upper (k.map bin) := by
  have h : (words 16 1).all (fun k => decide (lookup k rows ≤ upper (k.map bin))) = true := by
    decide +kernel
  intro k hk
  rw [← lookup_eq]
  exact of_decide_eq_true (List.all_eq_true.mp h k hk)

private theorem check₂ : ∀ k ∈ words 16 2, pair k ≤ upper (k.map bin) := by
  have h : (words 16 2).all (fun k => decide (lookup k rows + lookup (k.map coarse) rows ≤
      upper (k.map bin))) = true := by decide +kernel
  intro k hk
  rw [pair, ← lookup_eq, ← lookup_eq]
  exact of_decide_eq_true (List.all_eq_true.mp h k hk)

private theorem triple_nonpos {k : List ℕ} (hk : k.length = 3) : coeff k ≤ 0 := by
  have h : ∀ r ∈ rows, r.key.length = 3 → r.sign = -1 ∧ r.key ≠ [2001] := by decide +kernel
  have hz : (rows.map fun _ => (0 : ℤ)).sum = 0 := by simp
  refine le_trans ?_ hz.le
  refine List.sum_le_sum fun r hr => ?_
  by_cases he : k = r.key
  · obtain ⟨hs,hn⟩ := h r hr (he ▸ hk)
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    simp [incidence,hs,hn,he]
  · simp [incidence, he]

private theorem check₃ : ∀ k ∈ words 16 3, coeff k ≤ upper (k.map bin) := by
  have h : (words 16 3).all (fun k => decide (k.length = 3 ∧
      (0 ≤ upper (k.map bin) ∨ lookup k rows ≤ upper (k.map bin)))) = true := by decide +kernel
  intro k hk
  obtain ⟨hl,hu⟩ := of_decide_eq_true (List.all_eq_true.mp h k hk)
  rcases hu with hp | hp
  · exact (triple_nonpos hl).trans hp
  · rwa [← lookup_eq]

private theorem envelope_le {s : List ℕ} (h : s.Pairwise (· ≤ ·))
    (hl : s.length ≤ 7) (hb : ∀ i ∈ s, i < 5) : envelope s ≤ 740377358 := by
  have hm := mem_words (by decide : 5 ≤ 25) h rfl hb
  have hc : ∀ n : Fin 8, (words 5 n.val).all (fun xs => decide (envelope xs ≤ 740377358)) =
      true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (hc ⟨s.length,Nat.lt_succ_of_le hl⟩) s hm)

/-- Bin the sorted low labels before checking the positive ranks. -/
theorem units_le {s : List ℕ} (hs : s.Pairwise (· ≤ ·)) (hb : ∀ i ∈ s, i < 16)
    (hl : s.length ≤ 7) : units s ≤ 740377358 := by
  have hm : (s.map bin).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    refine hs.imp fun {i j} hij => ?_
    unfold bin
    split_ifs <;> omega
  have hc : ∀ i ∈ s.map bin, i < 5 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    unfold bin
    split_ifs <;> decide
  have h4 : part coeff s 4 ≤ part fourth (s.map bin) 4 := by
    rw [part, part, sub_map, List.map_map]
    exact List.sum_le_sum fun k hk => fourth_le k (List.mem_sublistsLen.mp hk).2
  refine (regroup s hb).trans (le_trans ?_
    (envelope_le hm (by simpa only [List.length_map] using hl) hc))
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (part_le hs hb 1 coeff upper check₁)) (part_le hs hb 2 pair upper check₂))
    (part_le hs hb 3 coeff upper check₃)) h4

/-- The high ranks disappear before taking any absolute values. -/
theorem positive_le {N q : ℕ} (hq : q ∈ live N) :
    V17.positive N (N-q) ≤ 74.0377358 := by
  refine max_le ?_ (by norm_num)
  by_cases hw : 0 < W N (N-q)
  · have hl := Z19.rank_le_seven hq hw
    have hs : (V20.low N (N-q)).Pairwise (· ≤ ·) :=
      (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
    have hb : ∀ i ∈ V20.low N (N-q), i < 16 :=
      fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    have hn : (V20.low N (N-q)).length ≤ 7 :=
      (List.length_filter_le _ _).trans ((X08.budget hq).1.trans_le hl)
    have hu : (units (V20.low N (N-q)) : ℝ) ≤ 740377358 := by
      exact_mod_cast units_le hs hb hn
    rw [W, ite_eq_left (mem_filter.mp hq).2.1, V20.units_low]
    linarith only [hu]
  · exact (le_of_not_gt hw).trans (by norm_num)

theorem residual_payment_le {N q : ℕ} (hq : q ∈ live N) :
    U20.residual N (N-q) + pay (charge N) (N-q) * J19.U N q ≤ 74.0377358 := by
  rw [J19.residual_add_payment hq]
  exact positive_le hq

/-- Each live prime contributes its capped payment and at most one residual. -/
theorem total_le_live (N : ℕ) : Five.total N ≤ 74.0377358 * (live N).card := by
  have h : (∑ i ∈ Ico 3 8, reduced N (charge N) i) ≤
      ∑ q ∈ live N, U20.residual N (N-q) := by
    simp only [reduced, sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun q _ => ?_
    rw [sum_ite_eq]
    split
    · exact le_rfl
    · exact le_max_right _ _
  rw [J19.total_eq_three]
  change _ + Z19.bill N (J19.U N) ≤ _
  rw [J19.bill_eq_min]
  refine (add_le_add h le_rfl).trans ?_
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _q ∈ live N, (74.0377358 : ℝ) := by
      refine sum_le_sum fun q hq => ?_
      rw [V17.residual_add_min]
      exact positive_le hq
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem total_le_early (N : ℕ) : Five.total N ≤ 74.0377358 * Early.total N :=
  (total_le_live N).trans (mul_le_mul_of_nonneg_left (live_le_early N) (by norm_num))

/-- No angular, progression or signed-score estimates are assumed. -/
theorem total_upper {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    Five.total N ≤ 4738489.1289358 * H N := by
  linarith only [total_le_early N, Early.total_upper hn he]

theorem total_nonneg (N : ℕ) : 0 ≤ Five.total N := by
  rw [J19.total_eq_three]
  change 0 ≤ _ + Z19.bill N (J19.U N)
  rw [J19.bill_eq_min]
  exact add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_right _ _)
    (sum_nonneg fun q _ => le_min (le_max_right _ _)
      (sum_nonneg fun i _ => charge_nonneg N i (N-q)))

theorem abs_total_upper {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    |Five.total N| ≤ 4738489.1289358 * H N := by
  rw [abs_of_nonneg (total_nonneg N)]
  exact total_upper hn he

end Article169.M69
