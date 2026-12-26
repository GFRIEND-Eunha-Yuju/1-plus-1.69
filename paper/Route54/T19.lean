import Route53.S14

/-! Retain the constant term according to the number of available low factors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.T19
open Finset Tables Sift Joint V20 Thin J14a
variable {N p : ℕ}
private def extra (x : List ℕ) : ℤ :=
  match x with
  | [i] => if i < 1 then 478 else if i < 2 then 258 else
    if i < 4 then 178 else if i < 5 then 158 else 0
  | _ => 0

private theorem extra_pos (x : List ℕ) : 0 ≤ extra x := by
  unfold extra
  split
  · split_ifs <;> norm_num
  · exact le_rfl

-- Transpose the ledger and count extensions of subsequences as in M67.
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


/-- Seven times the triple cost is covered by the three pair rebates
and a quarter of the extra charge on its labels. -/
private theorem triple (x : List ℕ) (hx : x.length = 3) :
    0 ≤ 7 * coeff x + part coeff 2 x + 250000 * part extra 1 x := by
  rcases lookup x with e | ⟨r,hr,rfl,e⟩
  · have hp := sub_nonneg' x (Or.inl rfl)
    have ht : 0 ≤ part extra 1 x := List.sum_nonneg fun _ h => by
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
      exact extra_pos y
    linarith
  have tab : ∀ r ∈ rows, r.key.length = 3 →
      0 ≤ 7 * price r + part coeff 2 r.key + 250000 * part extra 1 r.key := by
    decide +kernel
  rw [e]
  exact tab r hr hx

private theorem grouped (s : List ℕ) (hl : s.length ≤ 9) :
    0 ≤ part coeff 2 s + part coeff 3 s + 1000000 * part extra 1 s := by
  have h := List.sum_le_sum (l := s.sublistsLen 3) (f := fun _ => (0 : ℤ))
    (g := fun x => 7 * coeff x + part coeff 2 x + 250000 * part extra 1 x)
    (fun x hx => triple x (List.length_of_sublistsLen hx))
  simp only [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate,
    smul_zero] at h
  change 0 ≤ 7 * part coeff 3 s + part (part coeff 2) 3 s +
    250000 * part (part extra 1) 3 s at h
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
  linarith only [h,h₁,mul_le_mul_of_nonneg_right hl' (sub_nonneg' s (Or.inl rfl)),
    mul_le_mul_of_nonneg_right hn ht]


private theorem singles (s : List ℕ) (hs : ∀ i ∈ s, i < 16) :
    1000000 * part extra 1 s ≤ part coeff 1 s + 9412340 * (s.map tariff).sum +
      12500000 * (s.length:ℤ) := by
  have tab : ∀ a ∈ range 16, 1000000 * extra [a] ≤
      coeff [a] + 9412340 * tariff a + 12500000 := by decide +kernel
  induction s with
  | nil => simp [part]
  | cons a s ih =>
    have ht := tab a (mem_range.mpr (hs a List.mem_cons_self))
    have hu := ih (fun i hi => hs i (List.mem_cons_of_mem _ hi))
    have he (f : List ℕ → ℤ) : part (fun x => f (a::x)) 0 s = f [a] := by
      simp [part, List.sublistsLen_zero]
    rw [step, step, he, he, List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    linarith only [hu,ht]

private theorem short (s : List ℕ) (hl : s.length ≤ 9) (hs : ∀ i ∈ s, i < 16) :
    14292453 - 9412340 * (s.map tariff).sum ≤ units s := by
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
  have hd := sub_nonneg' (s.map coarse) (Or.inl rfl)
  unfold part at ha hb hc hd
  split_ifs at * <;> omega



/-- The minimum charge at length ten or eleven under the strict integer cost cap. -/
private theorem long (s : List ℕ) (hs : ∀ i ∈ s, i < 16) (hl : 10 ≤ s.length)
    (ho : s.Pairwise (· ≤ ·)) (hc : (s.map X08.pr).sum < 1149) :
    476 ≤ (s.map tariff).sum := by
  have hh := List.length_nsmul_le_sum (s.map X08.pr) 100 (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact X08.pr_mono 0 i (Nat.zero_le _) ((hs i hi).trans (by decide)))
  rw [List.length_map, smul_eq_mul] at hh
  have he := X01.mem_enum (lo := 0) ho rfl
    (fun i hi => ⟨Nat.zero_le i, (hs i hi).trans (by decide)⟩) hc X08.pr_mono
  have ht : ∀ n ∈ [10,11], (X01.enum X08.pr n 1149 0).all
      (fun w => decide (476 ≤ (w.map tariff).sum)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (ht s.length (by simp; omega)) s he)

def credit (N p : ℕ) : ℝ :=
  if (low N (N-p)).length ≤ 9 then 1.4292453 else 0.0003085

theorem units_lower {m : ℕ} (hm : m < N) (hr : rough N m) :
    (if (low N m).length ≤ 9 then 14292453 else 3085) - 9412340 * ((low N m).map tariff).sum ≤ units (marks N m) := by
  let s := low N m
  have hlow : ∀ i ∈ s, i < 16 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  by_cases h : s.length ≤ 9
  · rw [ite_eq_left h, units_low]
    exact short s h hlow
  have hc : (s.map X08.pr).sum < 1149 := by
    have h₁ : s.Sublist (marks N m) := List.filter_sublist
    have h₂ := (List.dedup_sublist m.primeFactorsList).map (fun q => X08.pr (level N q))
    apply lt_of_le_of_lt ((h₁.map X08.pr).sum_le_sum fun _ _ => Nat.zero_le _)
    rw [marks, ((List.perm_insertionSort _ _).map X08.pr).sum_eq, List.map_map]
    exact (h₂.sum_le_sum fun _ _ => Nat.zero_le _).trans_lt (X08.rough_budget hm hr)
  have ho : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hs := long s hlow (by omega) ho hc
  rw [ite_eq_right h]
  change 3085 - 9412340 * (s.map tariff).sum ≤ _
  linarith only [hs, M67.units_lower hm hr]


theorem pointwise (hn : threshold ≤ N) (hp : p ∈ survivors N) :
    credit N p - 0.941234 * debitSum N p ≤ W N (N-p) := by
  obtain ⟨h,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp h).1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  have hl := ((F09.low_perm hn hr).map tariff).sum_eq
  have he : ((N-p).primeFactors.filter fun q => q ∈ latePrimes N) =
      (latePrimes N).filter fun q => q ∣ N-p := by
    ext q
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2, Nat.dvd_of_mem_primeFactors h.1⟩, fun h =>
      ⟨Nat.mem_primeFactors.mpr ⟨(F18.mem_late.mp h.1).1, h.2, (zero_lt_one.trans hr.1).ne'⟩, h.1⟩⟩
  rw [he, List.map_map] at hl
  simp only [Function.comp_def, Finset.sum_map_toList] at hl
  have hu := units_lower hm hr
  rw [hl] at hu

  rw [W, ite_eq_left hr]
  have hr' := Int.cast_le (R := ℝ) |>.mpr hu
  push_cast at hr'
  unfold credit debitSum rate
  split_ifs at * <;> linarith only [hr']

/-- Improvement over the original affine debit, counted only when positive. -/
def regained (N p : ℕ) : ℝ :=
  max 0 (credit N p + 0.058766 * debitSum N p - 18)

theorem credit_lower (N p : ℕ) : 0.0003085 ≤ credit N p := by
  unfold credit
  split <;> norm_num

theorem regained_nonneg (N p : ℕ) : 0 ≤ regained N p := le_max_left _ _

theorem regained_large (hd : 476 ≤ debitSum N p) : 9.9729245 ≤ regained N p :=
  le_trans (by linarith only [credit_lower N p, hd]) (le_max_right _ _)


/-- Every survivor with ten or more low factors recovers at least this much. -/
theorem regained_long (hn : threshold ≤ N) (hp : p ∈ survivors N)
    (hlen : 10 ≤ (low N (N-p)).length) : 9.9729245 ≤ regained N p := by
  obtain ⟨h,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp h).1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  have hl := ((F09.low_perm hn hr).map tariff).sum_eq
  have he : ((N-p).primeFactors.filter fun q => q ∈ latePrimes N) =
      (latePrimes N).filter fun q => q ∣ N-p := by
    ext q
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2, Nat.dvd_of_mem_primeFactors h.1⟩, fun h =>
      ⟨Nat.mem_primeFactors.mpr ⟨(F18.mem_late.mp h.1).1, h.2, (zero_lt_one.trans hr.1).ne'⟩, h.1⟩⟩
  rw [he, List.map_map] at hl
  simp only [Function.comp_def, Finset.sum_map_toList] at hl
  let s := low N (N-p)
  have hlow : ∀ i ∈ s, i < 16 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have ho : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hc : (s.map X08.pr).sum < 1149 := by
    have h₁ : s.Sublist (marks N (N-p)) := List.filter_sublist
    have h₂ := (List.dedup_sublist (N-p).primeFactorsList).map (fun q => X08.pr (level N q))
    apply lt_of_le_of_lt ((h₁.map X08.pr).sum_le_sum fun _ _ => Nat.zero_le _)
    rw [marks, ((List.perm_insertionSort _ _).map X08.pr).sum_eq, List.map_map]
    exact (h₂.sum_le_sum fun _ _ => Nat.zero_le _).trans_lt (X08.rough_budget hm hr)
  have ht := long s hlow hlen ho hc
  unfold s at ht
  rw [hl] at ht
  apply regained_large
  unfold debitSum rate
  exact_mod_cast ht

theorem clipped (hn : threshold ≤ N) (hp : p ∈ survivors N) :
    18 - debitSum N p + regained N p ≤ W N (N-p) := by
  have h : 18 - debitSum N p ≤ W N (N-p) := J14a.pointwise hn hp
  rw [regained, add_max, add_zero]
  exact max_le h (by linarith only [pointwise hn hp])

theorem negative_total (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ survivors N, max (-W N (N-p)) 0) ≤ 2979.491286744 * H N := by
  have h : ∀ p ∈ survivors N, max (-W N (N-p)) 0 ≤ 0.941234 * debitSum N p := by
    intro p hp
    apply max_le
    · linarith only [pointwise hn hp, credit_lower N p]
    · exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => (rate_bounds _ _).1)
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  linarith only [S14.debit_total hn he]

/-- Both branches retain the original signed weight on every surviving complement. -/
theorem original_lower (hn : threshold ≤ N) (he : Even N) :
    max (18 * ((survivors N).card : ℝ) + (∑ p ∈ survivors N, regained N p) - 3165.516 * H N)
      ((∑ p ∈ survivors N, credit N p) - 2979.491286744 * H N) ≤
      sumAP N (small N ordinary) (combined N) := by
  have eq : (∑ p ∈ survivors N, W N (N-p)) = sumAP N (small N ordinary) (combined N) := by
    rw [on_pool]
    exact sum_filter_of_ne fun p _ h => by_contra fun hr => h (by simp [W,hr])
  rw [← eq]
  apply max_le
  · have h := sum_le_sum (fun p hp => clipped hn (p := p) hp)
    rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at h
    linarith only [h, S14.debit_total hn he]
  · have h := sum_le_sum (fun p hp => pointwise hn (p := p) hp)
    rw [sum_sub_distrib, ← mul_sum] at h
    linarith only [h, S14.debit_total hn he]

theorem floor_original (hn : threshold ≤ N) (he : Even N) :
    -2979.491286744 * H N ≤ sumAP N (small N ordinary) (combined N) := by
  refine le_trans ?_ ((le_max_right _ _).trans (original_lower hn he))
  have h : 0 ≤ ∑ p ∈ survivors N, credit N p :=
    sum_nonneg fun p _ => le_trans (by norm_num) (credit_lower N p)
  linarith only [h]

theorem pooled (hn : threshold ≤ N) (he : Even N) : Joint.Pooled N 170.769 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  exact (mul_le_mul_of_nonneg_right (by norm_num [R] : R - 18 * 170.769 ≤ -2979.491286744)
    (P13.hpos (above hn)).le).trans (floor_original hn he)

end Article169.T19
