import Route54.T12
import Route55.D16
import Route55.L12
import Route55.Single55

/-! A nonuniform price for the signed word. Separate the first seven levels,
merge the remaining levels into four intervals, and retain the logarithmic
budget when checking the signed coefficients. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 280000000
open scoped Classical
namespace Article169.BE12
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


def bin (i : ℕ) : ℕ :=
  if i < 7 then i else if i < 10 then 7 else if i < 13 then 8 else if i = 13 then 9 else 10

private def upper : List ℕ → ℤ
  | [0] => -95094340
  | [1] => -140377358
  | [2] => -132452830
  | [3] => -121698113
  | [4] => -117735849
  | [5] => -109811321
  | [6] => -101886792
  | [7] => -92830189
  | [8] => -78113208
  | [9] => -70188679
  | [10] => -31698113
  | [0, 0] => 63396226
  | [0, 1] => 108679245
  | [0, 2] => 100754717
  | [0, 3] => 90000000
  | [0, 4] => 86037735
  | [0, 5] => 78113208
  | [0, 6] => 70188679
  | [0, 7] => 65283019
  | [0, 8] => 58301887
  | [0, 9] => 38490566
  | [0, 10] => 30566038
  | [1, 1] => 100754717
  | [1, 2] => 92830189
  | [1, 3] => 82075471
  | [1, 4] => 78113207
  | [1, 5] => 70188679
  | [1, 6] => 62264151
  | [1, 7] => 57358491
  | [1, 8] => 50377358
  | [1, 9] => 30566038
  | [1, 10] => 22641509
  | [2, 2] => 84905660
  | [2, 3] => 74150943
  | [2, 4] => 70188679
  | [2, 5] => 62264151
  | [2, 6] => 54339623
  | [2, 7] => 49433962
  | [2, 8] => 42452830
  | [2, 9] => 22641509
  | [3, 3] => 63396226
  | [3, 4] => 59433962
  | [3, 5] => 51509434
  | [3, 6] => 43584906
  | [3, 7] => 38679245
  | [3, 8] => 31698113
  | [3, 9] => 11886792
  | [4, 4] => 55471698
  | [4, 5] => 47547170
  | [4, 6] => 39622642
  | [4, 7] => 34716981
  | [4, 8] => 27735849
  | [5, 5] => 39622642
  | [5, 6] => 31698113
  | [5, 7] => 26792453
  | [5, 8] => 19811321
  | [6, 6] => 23773585
  | [6, 7] => 18867925
  | [6, 8] => 11886792
  | [7, 7] => 13962264
  | [7, 8] => 6981132
  | [0, 0, 0] => -31698113
  | [0, 0, 1] => -76981132
  | [0, 0, 2] => -69056604
  | [0, 0, 3] => -58301887
  | [0, 0, 4] => -54339623
  | [0, 0, 5] => -46415094
  | [0, 0, 6] => -38490566
  | [0, 0, 7] => -30188679
  | [0, 0, 8] => -14716981
  | [0, 0, 9] => -6792453
  | [0, 1, 1] => -69056604
  | [0, 1, 2] => -61132075
  | [0, 1, 3] => -50377358
  | [0, 1, 4] => -46415094
  | [0, 1, 5] => -38490566
  | [0, 1, 6] => -32264151
  | [0, 1, 7] => -24339623
  | [0, 1, 8] => -6792453
  | [0, 2, 2] => -53207547
  | [0, 2, 3] => -43962264
  | [0, 2, 4] => -39056604
  | [0, 2, 5] => -34528302
  | [0, 2, 6] => -28773585
  | [0, 2, 7] => -16367925
  | [0, 3, 3] => -34339623
  | [0, 3, 4] => -31698113
  | [0, 3, 5] => -33113208
  | [0, 3, 6] => -21792453
  | [0, 3, 7] => -2830189
  | [0, 4, 4] => -28113208
  | [0, 4, 5] => -26603774
  | [0, 4, 6] => -15849057
  | [0, 5, 5] => -13018868
  | [1, 1, 1] => -61132075
  | [1, 1, 2] => -53207547
  | [1, 1, 3] => -45094340
  | [1, 1, 4] => -38867925
  | [1, 1, 5] => -37358491
  | [1, 1, 6] => -28301887
  | [1, 1, 7] => -13962264
  | [1, 2, 2] => -45660377
  | [1, 2, 3] => -38679245
  | [1, 2, 4] => -34905660
  | [1, 2, 5] => -27735849
  | [1, 2, 6] => -23867925
  | [1, 2, 7] => -5660377
  | [1, 3, 3] => -29056604
  | [1, 3, 4] => -28207547
  | [1, 3, 5] => -18396226
  | [1, 3, 6] => -7924528
  | [1, 4, 4] => -27358491
  | [1, 4, 5] => -12075472
  | [2, 2, 2] => -38490566
  | [2, 2, 3] => -30943396
  | [2, 2, 4] => -30566038
  | [2, 2, 5] => -23773585
  | [2, 2, 6] => -12735849
  | [2, 3, 3] => -26037736
  | [2, 3, 4] => -22735849
  | [2, 3, 5] => -3962264
  | [2, 4, 4] => -10188679
  | [3, 3, 3] => -5094340
  | [3, 3, 4] => -1132075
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


/-- Prices are in units of one seventy-millionth. -/
def fee (j : ℕ) : ℕ :=
  [371640080,417561690,366763460,561509435,561509435,491320753,
    162859270,148940540,93570400,0,0].getD j 0

def rate (i : ℕ) : ℝ := (fee (bin i) : ℝ) / 70000000

private def capUnits (s : List ℕ) : ℤ :=
  ((s.map fee).sum : ℤ) + if ∀ j ∈ s, 6 ≤ j then 1260000000 else 0

private def cost (j : ℕ) : ℕ :=
  [100,120,137,154,164,174,191,211,231,277,293].getD j 1149

private theorem mono : ∀ i j : ℕ, i ≤ j → j < 25 → cost i ≤ cost j := by
  have h : ∀ j : Fin 25, ∀ i : Fin 25, i.val ≤ j.val → cost i.val ≤ cost j.val :=
    by decide +kernel
  exact fun i j hij hj => h ⟨j,hj⟩ ⟨i,hij.trans_lt hj⟩ hij

private theorem cost_le (s : List ℕ) (hs : ∀ i ∈ s, i < 16) :
    ((s.map bin).map cost).sum ≤ (s.map X08.pr).sum := by
  have h : ∀ i : Fin 16, cost (bin i.val) ≤ X08.pr i.val := by decide +kernel
  rw [List.map_map]
  exact List.sum_le_sum fun i hi => h ⟨i,hs i hi⟩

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
    (X01.enum cost n 1149 0).all (fun xs => decide (7 * fast xs ≤ capUnits xs)) = true := by
  interval_cases n <;> decide +kernel

private theorem envelope_le {s : List ℕ} (h : s.Pairwise (· ≤ ·))
    (hl : s.length ≤ 7) (hb : ∀ i ∈ s, i < 25) (ht : (s.map cost).sum < 1149) :
    7 * envelope s ≤ capUnits s := by
  have hm := X01.mem_enum (lo := 0) h rfl (fun i hi => ⟨Nat.zero_le _,hb i hi⟩) ht mono
  have hu := of_decide_eq_true (List.all_eq_true.mp (certified _ hl) s hm)
  simpa only [fast, scan_eq, envelope] using hu

/-- Preserve the signed pair and triple contributions before bounding the whole word. -/
private theorem units_le {s : List ℕ} (hs : s.Pairwise (· ≤ ·)) (hb : ∀ i ∈ s, i < 16)
    (hl : s.length ≤ 7) (ht : (s.map X08.pr).sum < 1149) :
    7 * units s ≤ capUnits (s.map bin) := by
  have hm : (s.map bin).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    refine hs.imp fun {i j} hij => ?_
    unfold bin
    split_ifs <;> omega
  have hc : ∀ i ∈ s.map bin, i < 25 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    unfold bin
    split_ifs <;> omega
  have h4 : part coeff s 4 ≤ part fourth (s.map bin) 4 := by
    rw [part, part, sub_map, List.map_map]
    exact List.sum_le_sum fun k hk => fourth_le k (List.mem_sublistsLen.mp hk).2

  refine le_trans (mul_le_mul_of_nonneg_left ((regroup s hb).trans ?_) (by decide : (0:ℤ) ≤ 7))
    (envelope_le hm (by simpa only [List.length_map] using hl) hc
      ((cost_le s hb).trans_lt ht))
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (part_le hs hb 1 coeff upper check₁)) (part_le hs hb 2 pair upper check₂))
    (part_le hs hb 3 coeff upper check₃)) h4

open Thin
variable {N q : ℕ}


/-- A feasible word attaining the uniform price under the integer budget. -/
theorem extremal :
    ([3,3,3,4,4,4,4].map X08.pr).sum = 1118 ∧
    units [3,3,3,4,4,4,4] = 561509435 := by
  decide +kernel


theorem rate_nonneg (i : ℕ) : 0 ≤ rate i := by unfold rate; positivity

theorem rate_le (i : ℕ) : rate i ≤ 561509435 / 70000000 := by
  have h : ∀ j : Fin 11, fee j.val ≤ 561509435 := by decide +kernel
  have hi : bin i < 11 := by unfold bin; split_ifs <;> omega
  exact div_le_div_of_nonneg_right (by exact_mod_cast h ⟨_,hi⟩) (by norm_num)

theorem rate_zero {i : ℕ} (hi : 13 ≤ i) : rate i = 0 := by
  have h : bin i = 9 ∨ bin i = 10 := by unfold bin; split_ifs <;> omega
  rcases h with h | h <;> norm_num [rate,h,fee,List.getD]

private theorem cap_floor (s : List ℕ) : 7 * 47547168 ≤ capUnits s := by
  unfold capUnits
  split
  · omega
  next h =>
    push Not at h
    obtain ⟨j,hj,hj'⟩ := h
    have hp : ∀ k : Fin 6, 7 * 47547168 ≤ fee k.val := by decide +kernel
    have hle : fee j ≤ (s.map fee).sum := by
      induction s with
      | nil => simp at hj
      | cons i s ih =>
        rw [List.map_cons,List.sum_cons]
        rcases List.mem_cons.mp hj with rfl | hj
        · omega
        · exact (ih hj).trans (Nat.le_add_left _ _)
    have hf : 7 * 47547168 ≤ fee j := hp ⟨j,hj'⟩
    omega

private theorem high_of_all (hn : threshold ≤ N) (hq : q ∈ live N)
    (hall : ∀ i ∈ (V20.low N (N-q)).map bin, 6 ≤ i) :
    q ∈ K05.base N (Cut.high N) := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hq
  have hp : q ∈ pool N := mem_filter.mpr
    ⟨(mem_sdiff.mp hc).1,hr.1,(Exceptions.conditions hc hr).2.2.1⟩
  refine mem_filter.mpr ⟨hp,fun r hpr hd => ?_⟩
  obtain ⟨hlt,hpr⟩ := mem_filter.mp hpr
  have hlt' : r < Cut.high N := mem_range.mp hlt
  have hm := hpr.mem_primeFactors hd (lt_trans Nat.zero_lt_one hr.1).ne'
  have hl := (F09.level_lt_iff hn).mpr (hlt'.trans_le (G17.high_le_start hn))
  have hm' : level N r ∈ V20.low N (N-q) := by
    rw [(F09.low_perm hn hr).mem_iff]
    exact List.mem_map.mpr ⟨r,mem_toList.mpr (mem_filter.mpr
      ⟨hm,(F09.level_iff_late hn hr hm).mp hl⟩),rfl⟩
  have hi := hall _ (List.mem_map.mpr ⟨_,hm',rfl⟩)
  have h6 : 5 < level N r := by unfold bin at hi; split_ifs at hi <;> omega
  have h := Top.edge_le (by decide : 5 < 24) h6
  change (((667:ℚ) / 4000 : ℚ) : ℝ) ≤ _ at h
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hx := Real.log_lt_log (by exact_mod_cast hpr.pos : (0:ℝ) < r)
    (Nat.lt_ceil.mp hlt' : (r:ℝ) < (N:ℝ) ^ (0.16:ℝ))
  rw [Real.log_rpow (zero_lt_one.trans hN)] at hx
  push_cast at h
  linarith only [(div_lt_iff₀ (Real.log_pos hN)).mpr hx,h]

private theorem rate_sum (s : List ℕ) :
    (s.map rate).sum = (((s.map bin).map fee).sum : ℝ) / 70000000 := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.cast_add,add_div,rate]

/-- The actual bill is covered by a single high-sector charge and the weighted marks. -/
theorem bill_le (hn : threshold ≤ N) (hq : q ∈ live N) :
    max (V17.positive N (N-q)) (pay (charge N) (N-q)) ≤
      ((V20.low N (N-q)).map rate).sum +
        (if q ∈ K05.base N (Cut.high N) then (18:ℝ) else 0) := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hq
  obtain ⟨hp,hl,_⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hp.pos.trans hl) hp.pos
  let s := V20.low N (N-q)
  have hc0 : (7:ℝ) * 47547168 ≤ capUnits (s.map bin) := by exact_mod_cast cap_floor (s.map bin)
  refine le_trans (b := (capUnits (s.map bin):ℝ) / 70000000) ?_ ?_
  · refine max_le (max_le ?_ (by linarith only [hc0])) ?_
    · by_cases hw : 0 < W N (N-q)
      · have hs : s.Pairwise (· ≤ ·) :=
          (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
        have hb : ∀ i ∈ s, i < 16 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
        have hlen : s.length ≤ 7 :=
          (List.length_filter_le _ _).trans ((X08.budget hq).1.trans_le (Z19.rank_le_seven hq hw))
        have h : (7:ℝ) * units s ≤ capUnits (s.map bin) := by
          exact_mod_cast units_le hs hb hlen (BD16.low_cost hm hr)
        rw [W,ite_eq_left hr,V20.units_low]
        change (units s : ℝ) / 10^7 ≤ _
        linarith only [h]
      · linarith only [hc0,le_of_not_gt hw]
    · linarith only [hc0,U17.pay_le hm]
  · rw [rate_sum]
    change _ ≤ (((s.map bin).map fee).sum:ℝ) / 70000000 + _
    unfold capUnits
    split
    · rename_i hall
      rw [ite_eq_left (high_of_all hn hq hall)]
      rw [Int.cast_add,Int.cast_natCast,Int.cast_ofNat]
      exact le_of_eq (by ring)
    · simp only [add_zero,Int.cast_natCast]
      exact le_add_of_nonneg_right (by split <;> norm_num)


/-- Each distinct late prime carries its own rate, also for repeated labels. -/
theorem weighted_hits (hn : threshold ≤ N) :
    (∑ p ∈ live N, ((V20.low N (N-p)).map rate).sum) ≤
      ∑ q ∈ latePrimes N, rate (level N q) * S14.count N q := by
  have sub : live N ⊆ V20.survivors N := by
    rw [R55.survivors_eq hn]
    exact R55.live_subset hn
  have row (p : ℕ) (hp : p ∈ live N) :
      ((V20.low N (N-p)).map rate).sum ≤
        ∑ q ∈ latePrimes N, if q ∣ N-p then rate (level N q) else 0 := by
    have hs := ((F09.low_perm hn (mem_filter.mp hp).2.1).map rate).sum_eq
    rw [List.map_map] at hs
    simp only [Function.comp_def, Finset.sum_map_toList] at hs
    rw [hs, ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => rate_nonneg _)
    intro q hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).2,Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1⟩
  refine (sum_le_sum row).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun q _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,S14.count]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))) (rate_nonneg _)

/-- High words and the off-diagonal charge share one copy of the high base. -/
theorem weighted_dead (hn : threshold ≤ N) :
    Top.total N + 18 * ((Cut.dead N).card:ℝ) ≤
      (∑ q ∈ latePrimes N, rate (level N q) * S14.count N q) +
      18 * ((K05.base N (Cut.high N)).card:ℝ) := by
  have h := sum_le_sum (s := live N) fun q hq => bill_le hn hq
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h
  have hs : (live N).filter (fun q => q ∈ K05.base N (Cut.high N)) ∪ Cut.dead N ⊆
      K05.base N (Cut.high N) := union_subset (fun _ hq => (mem_filter.mp hq).2)
        (R56.dead_subset_base hn)
  have hc := card_le_card hs
  rw [card_union_of_disjoint ((Shared.apart N).mono_left (filter_subset _ _))] at hc
  have hu := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_add] at hu
  rw [V17.total_eq_sum_max hn]
  linarith only [h,weighted_hits hn,hu]

/-- The weighted estimate uses zero price on labels thirteen to fifteen. -/
theorem weighted (hn : threshold ≤ N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤
      (∑ q ∈ latePrimes N, rate (level N q) * S14.count N q) +
      18 * ((K05.base N (Cut.high N)).card:ℝ) + 18 * (H N / 10^100) := by
  have ho : (OffDiagonal.count N : ℝ) ≤ Sector.highB N :=
    Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  linarith only [weighted_dead hn,ho,R56.highB_le hn]

/-- Uniform specialization at the extremal seven-letter rate. -/
theorem aggregate (hn : threshold ≤ N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤
      (561509435 / 70000000) * (∑ q ∈ latePrimes N, S14.count N q) +
      18 * ((K05.base N (Cut.high N)).card:ℝ) + 18 * (H N / 10^100) := by
  refine (weighted hn).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [mul_sum]
  exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (rate_le _)
    (by unfold S14.count; positivity)


/-- Group the exact weighted counts. A prime dividing N cannot occur in a pool hit. -/
theorem grouped (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, rate (level N q) * S14.count N q) =
    ∑ i ∈ range 16, rate i * J12a.bandCount N i := by
  have hm : ∀ q ∈ G19.late N, level N q ∈ range 16 := fun q hq =>
    mem_range.mpr ((F09.level_lt_iff hn).mpr (F18.mem_late.mp (mem_filter.mp hq).1).2.2)
  trans ∑ q ∈ G19.late N, rate (level N q) * S14.count N q
  · symm
    refine sum_subset (filter_subset _ _) fun q hq hh => ?_
    have ht : ((V20.survivors N).filter fun p => q ∣ N-p) = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      exact hh (mem_filter.mpr ⟨hq,F11.not_dvd_of_hit (mem_filter.mp hp).1
        (F18.mem_late.mp hq).1 hd⟩)
    simp [S14.count,ht]
  · rw [← sum_fiberwise_of_maps_to (g:=level N) hm]
    refine sum_congr rfl fun i _ => ?_
    rw [Band55.count_band,mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [(mem_filter.mp hq).2]

private theorem numeric :
    (∑ i ∈ range 16, rate i * ((BL09.width i : ℝ) * (BD19.cap i : ℝ))) ≤
      4.843618818743 := by
  norm_num [sum_range_succ, rate, fee, bin, BL09.width, BD19.cap, List.getD]

/-- Apply the existing band bounds with the new prices. -/
theorem weighted_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ latePrimes N, rate (level N q) * S14.count N q) ≤
      62.579652011 * H N + 432 * BL12.error N := by
  rw [grouped hn]
  have hp := P13.hpos (above hn)
  have hE : 0 ≤ BL12.error N := Band55.total_nonneg N
  have h (i : ℕ) (hi : i ∈ range 16) :
      rate i * J12a.bandCount N i ≤
        12.92002 * H N * (rate i * ((BL09.width i : ℝ) * (BD19.cap i : ℝ))) +
        27 * BL12.error N := by
    refine (mul_le_mul_of_nonneg_left (Single55.variable_band hn he (mem_range.mp hi))
      (rate_nonneg i)).trans ?_
    rw [mul_add]
    refine add_le_add (le_of_eq (by ring)) ?_
    change rate i * (3 * BL12.error N) ≤ _
    linarith only [mul_le_mul_of_nonneg_right (rate_le i) hE,hE]
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left numeric hp.le,hp]

/-- The finite joint bound keeps the absolute distribution error explicit. -/
theorem active24 (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤
      219.359652012 * H N + 502.2 * BL12.error N := by
  linarith only [weighted hn,weighted_upper hn he,BL12.high_upper hn he,P13.hpos (above hn)]

theorem joint (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 219.359653 * H N := by
  have h : BL12.error N ≤ H N / 10^139 := Band55.small_error hn hb
  linarith only [active24 hn he,h,P13.hpos (above hn)]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 219.359653 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact joint hn he hb

end Article169.BE12
