import Route53.Ideal53
import Route53.S14

/-! An upper bound for the five residual ranks and nineteen payments together.
We refine the coefficient comparison of M69 to seven bins and charge each
low mark separately. The terminal intervals use the estimates of S14. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 140000000
open scoped Classical
namespace Article169.T12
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
  if i = 0 then 0 else if i < 3 then 1 else if i < 4 then 2 else if i < 5 then 3
  else if i < 7 then 4 else if i < 12 then 5 else 6

private def upper : List ℕ → ℤ
  | [0] => -95094340
  | [1] => -132452830
  | [2] => -121698113
  | [3] => -117735849
  | [4] => -101886792
  | [5] => -87169811
  | [6] => -31698113
  | [0, 0] => 63396226
  | [0, 1] => 108679245
  | [0, 2] => 90000000
  | [0, 3] => 86037735
  | [0, 4] => 78113208
  | [0, 5] => 65283019
  | [0, 6] => 46415094
  | [1, 1] => 100754717
  | [1, 2] => 82075471
  | [1, 3] => 78113207
  | [1, 4] => 70188679
  | [1, 5] => 57358491
  | [1, 6] => 38490566
  | [2, 2] => 63396226
  | [2, 3] => 59433962
  | [2, 4] => 51509434
  | [2, 5] => 38679245
  | [2, 6] => 19811321
  | [3, 3] => 55471698
  | [3, 4] => 47547170
  | [3, 5] => 34716981
  | [3, 6] => 15849057
  | [4, 4] => 39622642
  | [4, 5] => 26792453
  | [4, 6] => 7924528
  | [5, 5] => 13962264
  | [0, 0, 0] => -31698113
  | [0, 0, 1] => -69056604
  | [0, 0, 2] => -58301887
  | [0, 0, 3] => -54339623
  | [0, 0, 4] => -38490566
  | [0, 0, 5] => -23773585
  | [0, 1, 1] => -53207547
  | [0, 1, 2] => -43962264
  | [0, 1, 3] => -39056604
  | [0, 1, 4] => -28773585
  | [0, 1, 5] => -7924528
  | [0, 2, 2] => -34339623
  | [0, 2, 3] => -31698113
  | [0, 2, 4] => -21792453
  | [0, 3, 3] => -28113208
  | [0, 3, 4] => -15849057
  | [1, 1, 1] => -38490566
  | [1, 1, 2] => -30943396
  | [1, 1, 3] => -30566038
  | [1, 1, 4] => -12735849
  | [1, 2, 2] => -26037736
  | [1, 2, 3] => -22735849
  | [1, 3, 3] => -10188679
  | [2, 2, 2] => -5094340
  | [2, 2, 3] => -1132075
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

private def capUnits (n : ℕ) : ℤ := if n < 2 then 180000000 else 82022000 * (n:ℤ)

/-- Evaluate each subsequence sum by sharing its computations on the tail. -/
private def scan (f : List ℕ → ℤ) (s : List ℕ) (k : ℕ) : ℤ :=
  List.rec (motive := fun _ => (List ℕ → ℤ) → ℕ → ℤ)
    (fun g n => match n with
      | 0 => g []
      | _+1 => 0)
    (fun a _ next g n => match n with
      | 0 => g []
      | j+1 => next g (j+1) + next (fun x => g (a::x)) j)
    s f k

private theorem scan_eq (f : List ℕ → ℤ) (s : List ℕ) (k : ℕ) :
    scan f s k = part f s k := by
  induction s generalizing f k with
  | nil => cases k <;> simp [scan, part, List.sublistsLen_zero]
  | cons a s ih =>
    cases k with
    | zero =>
      change f [] = _
      simp [part, List.sublistsLen_zero]
    | succ k =>
      change scan f s (k+1) + scan (fun x => f (a::x)) s k = _
      rw [ih, ih]
      simp only [part, List.sublistsLen_succ_cons, List.map_append, List.sum_append,
        List.map_map, Function.comp_def]

private def fast (s : List ℕ) : ℤ :=
  basePrice s + scan upper s 1 + scan upper s 2 + scan upper s 3 + scan fourth s 4

private theorem certified (n : ℕ) (h : n ≤ 7) :
    (words 7 n).all (fun xs => decide (fast xs ≤ capUnits xs.length)) = true := by
  interval_cases n <;> decide +kernel

private theorem envelope_le {s : List ℕ} (h : s.Pairwise (· ≤ ·))
    (hl : s.length ≤ 7) (hb : ∀ i ∈ s, i < 7) : envelope s ≤ capUnits s.length := by
  have hm := mem_words (by decide : 7 ≤ 25) h rfl hb
  have hu := of_decide_eq_true (List.all_eq_true.mp (certified _ hl) s hm)
  simpa only [fast, scan_eq, envelope] using hu

/-- Bin the sorted low labels before checking the positive ranks. -/
private theorem units_le {s : List ℕ} (hs : s.Pairwise (· ≤ ·)) (hb : ∀ i ∈ s, i < 16)
    (hl : s.length ≤ 7) : units s ≤ capUnits s.length := by
  conv_rhs => rw [← List.length_map (f := bin)]
  have hm : (s.map bin).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    refine hs.imp fun {i j} hij => ?_
    unfold bin
    split_ifs <;> omega
  have hc : ∀ i ∈ s.map bin, i < 7 := by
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

open Thin
variable {N q : ℕ}

theorem many_positive (hq : q ∈ live N) (hm : 2 ≤ smallCount N q) :
    V17.positive N (N-q) ≤ 8.2022 * (smallCount N q : ℝ) := by
  refine max_le ?_ (by positivity)
  by_cases hw : 0 < W N (N-q)
  · have hs : (V20.low N (N-q)).Pairwise (· ≤ ·) :=
      (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
    have hb : ∀ i ∈ V20.low N (N-q), i < 16 :=
      fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    have hl : (V20.low N (N-q)).length ≤ 7 :=
      (List.length_filter_le _ _).trans ((X08.budget hq).1.trans_le (Z19.rank_le_seven hq hw))
    have hu := units_le hs hb hl
    unfold smallCount at hm
    rw [capUnits, ite_eq_right (not_lt.mpr hm)] at hu
    have hc : (units (V20.low N (N-q)) : ℝ) ≤ 82022000 * (smallCount N q : ℝ) := by
      unfold smallCount
      exact_mod_cast hu
    rw [W, ite_eq_left (mem_filter.mp hq).2.1, V20.units_low]
    linarith only [hc]
  · exact (le_of_not_gt hw).trans (by positivity)

/-- The genuine local bill includes the larger of the positive weight and the payment. -/
theorem bill_le (hn : threshold ≤ N) (hq : q ∈ live N) :
    max (V17.positive N (N-q)) (pay (charge N) (N-q)) ≤
      8.2022 * (smallCount N q : ℝ) +
        (if q ∈ K05.base N (Cut.high N) then (18:ℝ) else 0) := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hq
  obtain ⟨hp,hl,_⟩ := Exceptions.conditions hc hr
  have hf := U17.pay_le (Nat.sub_lt (hp.pos.trans hl) hp.pos)
  by_cases hm : 2 ≤ smallCount N q
  · have h2 : (2:ℝ) ≤ smallCount N q := by exact_mod_cast hm
    refine le_trans (max_le (many_positive hq hm) (by linarith only [hf,h2])) ?_
    exact le_add_of_nonneg_right (by split <;> norm_num)
  have ha : q ∈ angles N := mem_filter.mpr ⟨hq,by omega⟩
  rw [V17.positive, max_eq_left (le_trans (by norm_num) (F06.W_angles ha).1)]
  split
  · have hz := Nat.cast_nonneg (α:=ℝ) (smallCount N q)
    exact max_le (by linarith only [hz,(F06.W_angles ha).2]) (by linarith only [hz,hf])
  · rename_i hout
    rcases F04.angles_cases hn ha with h|h|h
    · exact (hout (G17.zero_subset hn (mem_filter.mpr ⟨ha,h⟩))).elim
    · have hw := G17.weight_outside hn (mem_filter.mpr ⟨ha,h⟩) hout
      rw [h.2, Nat.cast_one]
      exact max_le (by linarith only [hw]) (by linarith only [hf])
    · have hw := F08.weight_le (mem_filter.mpr ⟨ha,h⟩)
      rw [h.2, Nat.cast_one]
      exact max_le (by linarith only [hw]) (by linarith only [hf])

theorem hits_le (hn : threshold ≤ N) :
    (∑ q ∈ live N, (smallCount N q : ℝ)) ≤ ∑ r ∈ latePrimes N, S14.count N r := by
  have sub : live N ⊆ V20.survivors N := by
    rw [R55.survivors_eq hn]
    exact R55.live_subset hn
  calc
    _ ≤ ∑ q ∈ live N, ∑ r ∈ latePrimes N, if r ∣ N-q then (1:ℝ) else 0 := by
      refine sum_le_sum fun q hq => ?_
      rw [F09.smallCount_eq hn (F01.live_subset_core N hq), ← sum_filter, sum_const,
        nsmul_eq_mul, mul_one]
      refine Nat.cast_le.mpr (card_le_card fun r hr => ?_)
      exact mem_filter.mpr ⟨(mem_filter.mp hr).2,Nat.dvd_of_mem_primeFactors (mem_filter.mp hr).1⟩
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun r _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,S14.count]
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))

theorem aggregate (hn : threshold ≤ N) :
    Top.total N + 18 * ((Cut.dead N).card:ℝ) ≤
      8.2022 * (∑ r ∈ latePrimes N, S14.count N r) +
      18 * ((K05.base N (Cut.high N)).card:ℝ) := by
  have h := sum_le_sum (s := live N) fun q hq => bill_le hn hq
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at h
  have hs : (live N).filter (fun q => q ∈ K05.base N (Cut.high N)) ∪ Cut.dead N ⊆
      K05.base N (Cut.high N) := union_subset (fun _ hq => (mem_filter.mp hq).2)
        (R56.dead_subset_base hn)
  have hc := card_le_card hs
  rw [card_union_of_disjoint ((Shared.apart N).mono_left (filter_subset _ _))] at hc
  have hu := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_add] at hu
  rw [V17.total_eq_sum_max hn]
  linarith only [h,hits_le hn,hu]

open Real
variable {b C : ℝ}
private def flag (i j : ℕ) : ℝ := if i ≤ j then 1 else 0

private def tail (N i : ℕ) : ℝ :=
  ∑ q ∈ latePrimes N, flag i (level N q) / ((q:ℝ)-1)

/-- The eligible prefix already removes the required amount from the full
reciprocal sum, even if some prime divisors of N occur in the interval. -/
private theorem tail_le (hn : threshold ≤ N) (i n : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 24)
    (hb : ordinary ≤ b) (hu : b ≤ 0.2945) (hedge : b ≤ (edges.getD i 0 : ℝ))
    (hc : C + 1/10^11 ≤ 2 * ∑ j ∈ range n,
      ((b-ordinary)/(b+ordinary))^(2*j+1) / (2*(j:ℝ)+1)) :
    tail N i ≤ 1.21901 - C := by
  have hN : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from above hn)
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hb' := ho.trans_le hb
  have hx := div_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b + ordinary by positivity)
  have hy : (b-ordinary)/(b+ordinary) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith only [ho])
  have hs := sum_range_le_log_div hx hy n
  have hid : (1 + (b-ordinary)/(b+ordinary))/(1 - (b-ordinary)/(b+ordinary)) =
      b/ordinary := by
    rw [div_eq_iff (sub_pos.mpr hy).ne']
    field_simp
    ring
  rw [hid] at hs
  have hlow : C ≤ ∑ p ∈ F11.eligible N (L12.primeBand N b), Z13.a p := by
    linarith only [hc,hs,L12.prefix_lower hn hb hu]
  have sub : F11.eligible N (L12.primeBand N b) ⊆
      (latePrimes N).filter (fun q => level N q < i) := by
    intro p hp
    obtain ⟨hm,hl⟩ := mem_sdiff.mp (mem_filter.mp hp).1
    obtain ⟨h,pr⟩ := mem_filter.mp hm
    have hlt : p < Cut.z N b := mem_range.mp h
    have hle : Cut.z N b ≤ highStart N := Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hu)
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (hlt.trans_le hle),pr⟩,hl⟩,?_⟩
    have hlog : log p / log N < b := by
      rw [div_lt_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN)]
      exact log_lt_log (by exact_mod_cast pr.pos) (Nat.lt_ceil.mp hlt)
    exact lt_of_not_ge fun hh => hlog.not_ge (hedge.trans ((V18.le_level_iff hi hi').mp hh))
  have hpref : C ≤ ∑ p ∈ latePrimes N with level N p < i, Z13.a p := by
    refine hlow.trans (sum_le_sum_of_subset_of_nonneg sub fun p hp _ => ?_)
    exact div_nonneg zero_le_one
      (sub_nonneg.mpr (by exact_mod_cast (F18.mem_late.mp (mem_filter.mp hp).1).1.one_le))
  have heq : (∑ p ∈ latePrimes N with level N p < i, Z13.a p) + tail N i =
      ∑ p ∈ latePrimes N, 1 / ((p:ℝ)-1) := by
    rw [tail,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases lt_or_ge (level N p) i with h | h
    · simp [flag,h,h.not_ge,Z13.a]
    · simp [flag,h,h.not_gt]
  linarith only [hpref,heq,G10.late_mass_lt hn]



theorem price_mass (hn : threshold ≤ N) :
    (∑ r ∈ latePrimes N, S14.price (level N r) / ((r:ℝ)-1)) ≤ 128.297 := by
  have h1 : tail N 1 ≤ 1.21901 - 0.1876 := by
    apply tail_le hn 1 5 (by decide) (by decide) (b:=0.105)
    all_goals norm_num [ordinary,edges,List.getD,sum_range_succ]
  have h2 : tail N 2 ≤ 1.21901 - 0.317 := by
    apply tail_le hn 2 6 (by decide) (by decide) (b:=0.1195)
    all_goals norm_num [ordinary,edges,List.getD,sum_range_succ]
  have h5 : tail N 5 ≤ 1.21901 - 0.5559 := by
    apply tail_le hn 5 9 (by decide) (by decide) (b:=0.15175)
    all_goals norm_num [ordinary,edges,List.getD,sum_range_succ]
  have h10 : tail N 10 ≤ 1.21901 - 0.8395 := by
    apply tail_le hn 10 12 (by decide) (by decide) (b:=0.2015)
    all_goals norm_num [ordinary,edges,List.getD,sum_range_succ]
  have heq (i : ℕ) : S14.price i =
      99.98 * 1 + 0.51 * flag 1 i + 1.29 * flag 2 i +
        2.56 * flag 5 i + 7.99 * flag 10 i := by
    unfold S14.price flag
    split_ifs <;> first | omega | norm_num
  calc
    _ = 99.98 * (∑ r ∈ latePrimes N, 1 / ((r:ℝ)-1)) + 0.51 * tail N 1 +
        1.29 * tail N 2 + 2.56 * tail N 5 + 7.99 * tail N 10 := by
      simp only [tail, mul_sum, ← sum_add_distrib, ← mul_div_assoc, ← add_div, heq]
    _ ≤ _ := by linarith only [h1,h2,h5,h10,G10.late_mass_lt hn]

theorem active24 (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 1964.08 * H N := by
  have hc : (∑ r ∈ latePrimes N, S14.count N r) ≤ 128.297 * H N := by
    refine (sum_le_sum fun _ hr => S14.row_upper hn he hr).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (price_mass hn) (P13.hpos (above hn)).le)
    rw [sum_mul]
    exact sum_le_sum fun _ _ => (div_mul_eq_mul_div _ _ _).ge
  have hb : (OffDiagonal.count N : ℝ) ≤ Sector.highB N :=
    Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  linarith only [aggregate hn,hc,hb,R56.highB_le hn,Concentration.wide hn he,P13.hpos (above hn)]

theorem active24_sum (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ Ico 3 8, reduced N (charge N) i) +
      (∑ i ∈ range 19, ∑ q ∈ live N, charge N i (N-q)) +
      18 * (OffDiagonal.count N : ℝ) ≤ 1964.08 * H N := by
  rw [V19.payment_eq_three]
  have h := Five.total_eq N
  unfold Five.total Five.fees at h
  rw [sub_left_inj] at h
  rw [h]
  exact active24 hn he

end Article169.T12

