import Route53.S14

/-! Reprice low labels using both pair rebates. The triple test applies
through length nine. Longer words are checked under the integer budget. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 50000000
open scoped Classical
namespace Article169.T14
open Finset Tables Sift Joint V20 Thin Real
variable {N p q : ℕ}

/-- Only the first three bands require a surcharge over the singleton debit. -/
def tariff (i : ℕ) : ℤ :=
  if i = 0 then 585600000 else if i = 1 then 414800000 else if i = 2 then 152100000
  else (debits.getD i 0 : ℤ)

private def extra : List ℕ → ℤ
  | [0] => 437298113
  | [1] => 274422642
  | [2] => 19647170
  | _ => 0

private theorem extra_pos (x : List ℕ) : 0 ≤ extra x := by
  unfold extra
  split <;> norm_num

-- The subsequence identities follow J14a and M69.
private def price (r : Row) : ℤ :=
  r.amp * (if r.key == [2001] then -r.sign else r.sign)

private def coeff (x : List ℕ) : ℤ :=
  (rows.map fun r => if x == r.key then price r else 0).sum

private theorem transpose (qs : List (List ℕ)) :
    (rows.map fun r => (r.amp:ℤ) * incidence qs r).sum = (qs.map coeff).sum := by
  induction qs with
  | nil => simp [incidence]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ← ih, coeff, ← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    simp only [incidence, List.count_cons, price]
    split_ifs <;> push_cast <;> ring

private theorem lookup (x : List ℕ) :
    coeff x = 0 ∨ ∃ r ∈ rows, x = r.key ∧ coeff x = price r := by
  unfold coeff
  have h := shape.2.1
  generalize rows = rs at *
  induction rs with
  | nil => exact Or.inl rfl
  | cons r rs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.sum_cons]
    by_cases hx : x = r.key
    · subst x
      right
      refine ⟨r,List.mem_cons_self,rfl,?_⟩
      have hz : (rs.map fun a => if r.key == a.key then price a else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
        exact ite_eq_right (fun e => hn (List.mem_map.mpr ⟨a,ha,(eq_of_beq e).symm⟩))
      rw [hz, add_zero, ite_eq_left (by simp)]
    · rw [ite_eq_right (by simpa using hx), zero_add]
      exact (ih hd).imp_right fun ⟨a,ha,e,he⟩ =>
        ⟨a,List.mem_cons_of_mem _ ha,e,he⟩

private def part (f : List ℕ → ℤ) (k : ℕ) (s : List ℕ) :=
  ((s.sublistsLen k).map f).sum

private theorem step (f : List ℕ → ℤ) (k a : ℕ) (s : List ℕ) :
    part f (k+1) (a::s) = part f (k+1) s + part (fun x => f (a::x)) k s := by
  simp only [part, List.sublistsLen_succ_cons, List.map_append, List.sum_append,
    List.map_map, Function.comp_def]

/-- Each k-subsequence belongs to exactly length minus k larger subsequences. -/
private theorem double (f : List ℕ → ℤ) (k : ℕ) (s : List ℕ) :
    part (part f k) (k+1) s = ((s.length:ℤ)-k) * part f k s := by
  induction s generalizing k f with
  | nil => cases k <;> simp [part, List.sublistsLen_zero]
  | cons a s ih =>
    cases k with
    | zero =>
      simp [part, List.sublistsLen_zero, List.sublistsLen_one, List.map_map,
        Function.comp_def, List.map_const', List.sum_replicate]
      ring
    | succ k =>
      have hs : part (part f (k+1)) (k+1) s = part f (k+1) s := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro x hx
        have he : x.sublistsLen (k+1) = [x] := by
          rw [← List.length_of_sublistsLen hx, List.sublistsLen_length]
        simp [part, he]
      rw [step, ih, step f k]
      have he : part (fun x => part f (k+1) (a::x)) (k+1) s =
          part (part f (k+1)) (k+1) s + part (part (fun x => f (a::x)) k) (k+1) s := by
        simp only [part, List.sublistsLen_succ_cons, List.map_append, List.sum_append,
          List.map_map, Function.comp_def, List.sum_map_add]
        rfl
      rw [he, hs, ih, List.length_cons]
      push_cast
      ring

private theorem nonneg {x : List ℕ} (h : x.length = 2 ∨ x.length = 4) : 0 ≤ coeff x := by
  rcases lookup x with e | ⟨r,hr,rfl,e⟩
  · exact e.ge
  have tab : ∀ r ∈ rows, r.key.length = 2 ∨ r.key.length = 4 → 0 ≤ price r := by
    decide +kernel
  exact e.symm ▸ tab r hr h

private theorem sub_nonneg' (s : List ℕ) {k : ℕ} (h : k = 2 ∨ k = 4) :
    0 ≤ part coeff k s := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact nonneg (by rw [List.length_of_sublistsLen hx]; exact h)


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


private theorem pair_eq (s : List ℕ) :
    part pair 2 s = part coeff 2 s + part coeff 2 (s.map coarse) := by
  simp only [part,sub_map,List.map_map,Function.comp_def]
  rw [← List.sum_map_add]
  rfl

private theorem pair_nonneg (s : List ℕ) : 0 ≤ part pair 2 s := by
  rw [pair_eq]
  exact add_nonneg (sub_nonneg' s (Or.inl rfl)) (sub_nonneg' _ (Or.inl rfl))

/-- The three pair rebates now include the charges on coarse labels. -/
private theorem triple (x : List ℕ) (hx : x.length = 3) :
    0 ≤ 28 * coeff x + 4 * part pair 2 x + part extra 1 x := by
  rcases lookup x with e | ⟨r,hr,rfl,e⟩
  · have hp := pair_nonneg x
    have ht : 0 ≤ part extra 1 x := List.sum_nonneg fun _ h => by
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
      exact extra_pos y
    linarith
  have tab : ∀ r ∈ rows, r.key.length = 3 →
      0 ≤ 28 * price r + 4 * part pair 2 r.key + part extra 1 r.key := by
    decide +kernel
  rw [e]
  exact tab r hr hx

private theorem grouped (s : List ℕ) (hl : s.length ≤ 9) :
    0 ≤ part pair 2 s + part coeff 3 s + part extra 1 s := by
  have h := List.sum_le_sum (l := s.sublistsLen 3) (f := fun _ => (0 : ℤ))
    (g := fun x => 28 * coeff x + 4 * part pair 2 x + part extra 1 x)
    (fun x hx => triple x (List.length_of_sublistsLen hx))
  simp only [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate,
    smul_zero] at h
  change 0 ≤ 28 * part coeff 3 s + 4 * part (part pair 2) 3 s +
    part (part extra 1) 3 s at h
  have h₁ : part (part (part extra 1) 2) 3 s = 2 * part (part extra 1) 3 s := by
    unfold part
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    change part (part extra 1) 2 x = 2 * part extra 1 x
    rw [double, List.length_of_sublistsLen hx]
    norm_num
  rw [double, double] at h₁
  rw [double] at h
  norm_num only [Nat.cast_ofNat] at h h₁
  have ht : 0 ≤ part extra 1 s := List.sum_nonneg fun _ h => by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    exact extra_pos y
  have hl' : (s.length : ℤ) ≤ 9 := by exact_mod_cast hl
  have hn : ((s.length:ℤ)-2) * (s.length-1 : ℤ) ≤ 56 := by
    nlinarith only [hl', Nat.cast_nonneg (α := ℤ) s.length]
  linarith only [h,h₁,mul_le_mul_of_nonneg_right hl' (pair_nonneg s),
    mul_le_mul_of_nonneg_right hn ht]

private theorem singles (s : List ℕ) (hs : ∀ i ∈ s, i < 16) :
    part extra 1 s + (if 0 ∈ s then 53207547 else 0) ≤
    part coeff 1 s + (s.map tariff).sum := by
  induction s with
  | nil => simp [part]
  | cons a s ih =>
    specialize ih (fun i hi => hs i (List.mem_cons_of_mem _ hi))
    rw [step, step, List.map_cons, List.sum_cons]
    have he (f : List ℕ → ℤ) : part (fun x => f (a::x)) 0 s = f [a] := by
      simp [part, List.sublistsLen_zero]
    rw [he, he, show 0 + 1 = (1:ℕ) from rfl]
    have hb : extra [a] + (if a = 0 then 53207547 else 0) ≤
        coeff [a] + tariff a := by
      have tab : ∀ i ∈ range 16, extra [i] + (if i = 0 then 53207547 else 0) ≤
          coeff [i] + tariff i := by decide +kernel
      exact tab a (mem_range.mpr (hs a List.mem_cons_self))
    by_cases h : a = 0
    · subst a
      simp only [List.mem_cons_self, ite_true] at *
      split at ih <;> omega
    simp only [List.mem_cons, or_iff_right (Ne.symm h), h, ite_false] at *
    split_ifs at * <;> omega

private theorem short (s : List ℕ) (hl : s.length ≤ 9) (hs : ∀ i ∈ s, i < 16) :
    180000000 - (s.map tariff).sum ≤ units s := by
  have he : s.filter (· < 16) = s := List.filter_eq_self.mpr fun i h => decide_eq_true (hs i h)
  have hh : (s.filter fun i => 16 ≤ i ∧ i < 24) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi h
    exact (hs i hi).not_ge (of_decide_eq_true h).1
  rw [units, transpose]
  simp only [queries, he, hh, List.flatMap_cons, List.flatMap_nil, List.map_append,
    List.sum_append, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero,
    show coeff [] = 180000000 by decide +kernel]
  have h0 : (List.map coeff (if 0 ∈ s then [[2001]] else [])).sum =
      if 0 ∈ s then -53207547 else 0 := by split <;> decide +kernel
  rw [h0]
  have ha := singles s hs
  have hb := grouped s hl
  have hc := sub_nonneg' s (Or.inr rfl)
  rw [pair_eq] at hb
  unfold part at ha hb hc
  split_ifs at * <;> omega


private theorem ten : (X01.enum X08.pr 10 1149 0).all
    (fun s => decide (180000000 - (s.map tariff).sum ≤ Pattern.score s)) = true := by decide +kernel

private theorem eleven : (X01.enum X08.pr 11 1149 0).all
    (fun s => decide (180000000 - (s.map tariff).sum ≤ Pattern.score s)) = true := by decide +kernel

private theorem budget {m : ℕ} (hm : m < N) (hr : rough N m) :
    ((low N m).map X08.pr).sum < 1149 := by
  let s := low N m
  have hc : (s.map X08.pr).sum < 1149 := by
    have h₁ : s.Sublist (marks N m) := List.filter_sublist
    have h₂ := (List.dedup_sublist m.primeFactorsList).map (fun q => X08.pr (level N q))
    apply lt_of_le_of_lt ((h₁.map X08.pr).sum_le_sum fun _ _ => Nat.zero_le _)
    rw [marks, ((List.perm_insertionSort _ _).map X08.pr).sum_eq, List.map_map]
    exact (h₂.sum_le_sum fun _ _ => Nat.zero_le _).trans_lt (X08.rough_budget hm hr)
  exact hc

theorem units_lower {m : ℕ} (hm : m < N) (hr : rough N m) :
    180000000 - ((low N m).map tariff).sum ≤ units (marks N m) := by
  rw [units_low]
  let s := low N m
  have hlow : ∀ i ∈ s, i < 16 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  by_cases h : s.length ≤ 9
  · exact short s h hlow
  have hc : (s.map X08.pr).sum < 1149 := budget hm hr
  have ho : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hl : s.length ≤ 11 := by
    have hh := List.length_nsmul_le_sum (s.map X08.pr) 100 (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact X08.pr_mono 0 i (Nat.zero_le _) ((hlow i hi).trans (by decide)))
    rw [List.length_map, smul_eq_mul] at hh
    omega
  have he := X01.mem_enum (lo := 0) ho rfl
    (fun i hi => ⟨Nat.zero_le i, (hlow i hi).trans (by decide)⟩) hc X08.pr_mono
  change 180000000 - (s.map tariff).sum ≤ units s
  rw [← Pattern.score_eq]
  rcases (show s.length = 10 ∨ s.length = 11 by omega) with hs | hs
  · rw [hs] at he
    exact of_decide_eq_true (List.all_eq_true.mp ten s he)
  · rw [hs] at he
    exact of_decide_eq_true (List.all_eq_true.mp eleven s he)


/-- Spend t units of the constant term per unit of logarithmic budget.
Clipping the residual cost at zero allows the use of upper row estimates. -/
def bill (t i : ℕ) : ℤ := max 0 (tariff i - (t:ℤ) * X08.pr i)
def rate (N t q : ℕ) : ℝ := (bill t (level N q) : ℝ) / 10^7
def debitSum (N t p : ℕ) := ∑ q ∈ latePrimes N with q ∣ N-p, rate N t q

private theorem shifted {m : ℕ} (hm : m < N) (hr : rough N m) (t : ℕ) :
    180000000 - (t:ℤ)*1148 - ((low N m).map (bill t)).sum ≤ units (marks N m) := by
  have ht := List.sum_le_sum (l := low N m) (f := tariff)
    (g := fun i => bill t i + (t:ℤ) * X08.pr i) (fun i _ =>
      sub_le_iff_le_add.mp (le_max_right 0 (tariff i - (t:ℤ) * X08.pr i)))
  rw [List.sum_map_add,List.sum_map_mul_left] at ht
  have he : ((low N m).map fun i => (X08.pr i : ℤ)).sum =
      (((low N m).map X08.pr).sum : ℤ) := by simp [List.map_map, Function.comp_def]
  rw [he] at ht
  have hb : (((low N m).map X08.pr).sum : ℤ) ≤ 1148 := by
    have := budget hm hr
    omega
  linarith only [ht,units_lower hm hr,mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg t)]

private theorem divided (t : ℕ) (s : Finset ℕ) (f : ℕ → ℤ) (y : ℤ)
    (h : 180000000 - (t:ℤ)*1148 - (∑ q ∈ s, f q) ≤ y) :
    (180000000 - (t:ℝ)*1148) / 10^7 - (∑ q ∈ s, (f q:ℝ) / 10^7) ≤ (y:ℝ)/10^7 := by
  have hh := (Int.cast_le (R:=ℝ)).mpr h
  push_cast at hh
  rw [← sum_div,← sub_div]
  exact div_le_div_of_nonneg_right hh (by norm_num)

theorem pointwise (hn : threshold ≤ N) (hp : p ∈ survivors N) (t : ℕ) :
    (180000000 - (t:ℝ)*1148) / 10^7 - debitSum N t p ≤ W N (N-p) := by
  obtain ⟨h,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp h).1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  have hl := ((F09.low_perm hn hr).map (bill t)).sum_eq
  have he : ((N-p).primeFactors.filter fun q => q ∈ latePrimes N) =
      (latePrimes N).filter fun q => q ∣ N-p := by
    ext q
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2, Nat.dvd_of_mem_primeFactors h.1⟩, fun h =>
      ⟨Nat.mem_primeFactors.mpr ⟨(F18.mem_late.mp h.1).1, h.2, (zero_lt_one.trans hr.1).ne'⟩, h.1⟩⟩
  rw [he, List.map_map] at hl
  simp only [Function.comp_def, Finset.sum_map_toList] at hl
  have hu := shifted hm hr t
  rw [hl] at hu
  rw [W,ite_eq_left hr]
  exact divided t _ (fun q => bill t (level N q)) _ hu

open G10
private theorem below_lt (hn : threshold ≤ N) (i : ℕ) (hi : i ≤ 24) (b : ℚ)
    (hedge : ∀ j ∈ range i, edges.getD (j+1) 0 ≤ b)
    (hb : Sift.ordinary ≤ (b : ℝ)) {C : ℝ} (hc : (b : ℝ) < 0.0870322 * exp C) :
    below N i < C := by
  simp only [below, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine lt_of_le_of_lt ?_ (prefix_lt hn hb hc)
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨h, hl⟩ := mem_filter.mp hq
    have hp := (F18.mem_late.mp h).1
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, hp⟩, (mem_sdiff.mp h).2⟩
    have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    rw [Cut.z, Nat.lt_ceil, ← log_lt_log_iff (by exact_mod_cast hp.pos : (0 : ℝ) < q)
      (rpow_pos_of_pos h0 _), log_rpow h0, ← div_lt_iff₀ (log_pos hN)]
    by_contra! hge
    refine hl.not_ge ((card_range i).symm.le.trans (card_le_card ?_))
    intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hj).trans_le hi),
      ((Rat.cast_le (K := ℝ)).mpr (hedge j hj)).trans hge⟩
  · intro q hq _
    have hp := (mem_filter.mp (mem_sdiff.mp hq).1).2
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))

private theorem certificate (hn : threshold ≤ N) (i : ℕ) (hi : i ≤ 24) (b : ℚ)
    (hedge : ∀ j ∈ range i, edges.getD (j+1) 0 ≤ b)
    (hb : Sift.ordinary ≤ (b : ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (hc : (b : ℝ) < 0.0870322 * ∑ j ∈ range 9, C^j / (j.factorial : ℝ)) :
    below N i < C :=
  below_lt hn i hi b hedge hb (hc.trans_le
    (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hC 9) (by norm_num)))



/-- Uniform integration of the price against the prime prefixes. -/
private theorem prefix_bound (hn : threshold ≤ N) :
    below N 1 < 0.18772 ∧
    below N 2 < 0.31707 ∧
    below N 3 < 0.43532 ∧
    below N 4 < 0.49485 ∧
    below N 5 < 0.55599 ∧
    below N 6 < 0.65025 ∧
    below N 7 < 0.74733 ∧
    below N 8 < 0.80836 ∧
    below N 11 < 0.92625 ∧
    below N 12 < 0.97075 ∧
    below N 13 < 1.01959 ∧
    below N 14 < 1.07796 ∧
    below N 15 < 1.10496 ∧
    below N 16 < 1.21904 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply certificate hn 1 (by decide) (21/200) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 2 (by decide) (239/2000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 3 (by decide) (269/2000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 4 (by decide) (571/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 5 (by decide) (607/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 6 (by decide) (667/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 7 (by decide) (147/800) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 8 (by decide) (25/128) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 11 (by decide) (879/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 12 (by decide) (919/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 13 (by decide) (193/800) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 14 (by decide) (1023/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 15 (by decide) (1051/4000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  · apply certificate hn 16 (by decide) (589/2000) (by decide +kernel) (by norm_num [ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]

theorem reciprocal_full (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, rate N 0 q * S14.price (level N q) / ((q:ℝ)-1)) ≤ 2553.04 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h11,h12,h13,h14,h15,h16⟩ := prefix_bound hn
  have tab (i : ℕ) (hi : i < 16) :
      (bill 0 i : ℝ) / 10^7 * S14.price i ≤
        1686 * (if i < 1 then 1 else 0) +
        2620 * (if i < 2 then 1 else 0) +
        310 * (if i < 3 then 1 else 0) +
        40 * (if i < 4 then 1 else 0) +
        53 * (if i < 5 then 1 else 0) +
        82 * (if i < 6 then 1 else 0) +
        52 * (if i < 7 then 1 else 0) +
        1 * (if i < 8 then 1 else 0) +
        31 * (if i < 11 then 1 else 0) +
        102 * (if i < 12 then 1 else 0) +
        89 * (if i < 13 then 1 else 0) +
        89 * (if i < 14 then 1 else 0) +
        343 * (if i < 15 then 1 else 0) +
        357 * (if i < 16 then 1 else 0) := by
    interval_cases i <;> norm_num [bill,tariff,debits,X08.pr,S14.price,List.getD,max_def]
  calc
    _ ≤ 1686 * below N 1 +
        2620 * below N 2 +
        310 * below N 3 +
        40 * below N 4 +
        53 * below N 5 +
        82 * below N 6 +
        52 * below N 7 +
        1 * below N 8 +
        31 * below N 11 +
        102 * below N 12 +
        89 * below N 13 +
        89 * below N 14 +
        343 * below N 15 +
        357 * below N 16 := by
      simp only [below,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hp,_,hu⟩ := F18.mem_late.mp hq
      have ht := tab _ ((F18.low_iff (above hn) hp).mpr hu)
      rw [div_eq_mul_one_div]
      simp only [← mul_assoc,← add_mul]
      exact mul_le_mul_of_nonneg_right ht
        (div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le)))
    _ ≤ _ := by linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h11,h12,h13,h14,h15,h16]

theorem reciprocal_shifted (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, rate N 156790 q * S14.price (level N q) / ((q:ℝ)-1)) ≤ 2191.16 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h11,h12,h13,h14,h15,_⟩ := prefix_bound hn
  have tab (i : ℕ) (hi : i < 16) :
      (bill 156790 i : ℝ) / 10^7 * S14.price i ≤
        1719 * (if i < 1 then 1 else 0) +
        2650 * (if i < 2 then 1 else 0) +
        337 * (if i < 3 then 1 else 0) +
        56 * (if i < 4 then 1 else 0) +
        75 * (if i < 5 then 1 else 0) +
        111 * (if i < 6 then 1 else 0) +
        84 * (if i < 7 then 1 else 0) +
        62 * (if i < 8 then 1 else 0) +
        69 * (if i < 11 then 1 else 0) +
        121 * (if i < 12 then 1 else 0) +
        114 * (if i < 13 then 1 else 0) +
        117 * (if i < 14 then 1 else 0) +
        184 * (if i < 15 then 1 else 0) := by
    interval_cases i <;> norm_num [bill,tariff,debits,X08.pr,S14.price,List.getD,max_def]
  calc
    _ ≤ 1719 * below N 1 +
        2650 * below N 2 +
        337 * below N 3 +
        56 * below N 4 +
        75 * below N 5 +
        111 * below N 6 +
        84 * below N 7 +
        62 * below N 8 +
        69 * below N 11 +
        121 * below N 12 +
        114 * below N 13 +
        117 * below N 14 +
        184 * below N 15 := by
      simp only [below,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hp,_,hu⟩ := F18.mem_late.mp hq
      have ht := tab _ ((F18.low_iff (above hn) hp).mpr hu)
      rw [div_eq_mul_one_div]
      simp only [← mul_assoc,← add_mul]
      exact mul_le_mul_of_nonneg_right ht
        (div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le)))
    _ ≤ _ := by linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h11,h12,h13,h14,h15]

private theorem rate_nonneg (N t q : ℕ) : 0 ≤ rate N t q :=
  div_nonneg (by exact_mod_cast (show 0 ≤ bill t (level N q) from le_max_left _ _))
    (by norm_num)

private theorem total (hn : threshold ≤ N) (he : Even N) {t : ℕ} {C : ℝ}
    (hc : (∑ q ∈ latePrimes N, rate N t q * S14.price (level N q) / ((q:ℝ)-1)) ≤ C) :
    (∑ p ∈ survivors N, debitSum N t p) ≤ C * H N := by
  calc
    _ = ∑ q ∈ latePrimes N, rate N t q * S14.count N q := by
      simp only [debitSum,sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl
    _ ≤ (∑ q ∈ latePrimes N, rate N t q * S14.price (level N q) / ((q:ℝ)-1)) * H N := by
      rw [sum_mul]
      refine sum_le_sum fun q hq => ?_
      exact (mul_le_mul_of_nonneg_left (S14.row_upper hn he hq)
        (rate_nonneg N t q)).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le

theorem debit_total (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ survivors N, debitSum N 0 p) ≤ 2553.04 * H N :=
  total hn he (reciprocal_full hn)

theorem negative_total (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ survivors N, max (-W N (N-p)) 0) ≤ 2191.16 * H N := by
  refine le_trans ?_ (total hn he (reciprocal_shifted hn))
  refine sum_le_sum fun p hp => max_le ?_ (sum_nonneg fun _ _ => rate_nonneg _ _ _)
  have h := pointwise hn hp 156790
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

/-- With no shift the entire constant survives. The shifted price also
gives an unconditional lower bound independent of the survivor count. -/
theorem original_lower (hn : threshold ≤ N) (he : Even N) :
    max (-2191.16 * H N) (18 * ((survivors N).card:ℝ) - 2553.04 * H N) ≤
      sumAP N (small N ordinary) (combined N) := by
  have eq : (∑ p ∈ survivors N, W N (N-p)) = sumAP N (small N ordinary) (combined N) := by
    rw [on_pool]
    exact sum_filter_of_ne fun p _ h => by_contra fun hr => h (by simp [W,hr])
  rw [← eq]
  apply max_le
  · have ht := (sum_le_sum fun p _ => le_max_left (-W N (N-p)) 0).trans (negative_total hn he)
    rw [sum_neg_distrib] at ht
    linarith only [ht]
  · have ht := sum_le_sum (s := survivors N) (fun p hp => pointwise hn hp 0)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at ht
    rw [Nat.cast_zero, zero_mul, sub_zero] at ht
    linarith only [ht,debit_total hn he]

theorem floor_original (hn : threshold ≤ N) (he : Even N) :
    -2191.16 * H N ≤ sumAP N (small N ordinary) (combined N) :=
  (le_max_left _ _).trans (original_lower hn he)

theorem pooled (hn : threshold ≤ N) (he : Even N) : Joint.Pooled N 126.98 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [full_lower]
  exact (mul_le_mul_of_nonneg_right (by norm_num [R] : R - 18 * 126.98 ≤ -2191.16)
    (P13.hpos (above hn)).le).trans (floor_original hn he)

end Article169.T14
