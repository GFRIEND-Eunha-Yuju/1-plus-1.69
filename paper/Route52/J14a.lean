import Article169

/-! A first moment estimate for the original signed weight. Charge each distinct
low prime once, distributing the negative triples among their three labels. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.J14a
open Finset Tables Sift Joint V20 Thin Real
variable {N p q : ℕ}

/-- Charge per distinct prime, in unscaled weight units. -/
def tariff (i : ℕ) : ℤ :=
  if i < 1 then 63 else if i < 2 then 41 else if i < 3 then 32 else
  if i < 4 then 31 else if i < 5 then 28 else if i < 7 then 11 else if i < 10 then 10 else 9

private def extra (x : List ℕ) : ℤ :=
  match x with
  | [i] => if i < 1 then 48 else if i < 2 then 26 else
    if i < 4 then 18 else if i < 5 then 16 else 0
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
    0 ≤ 7 * coeff x + part coeff 2 x + 2500000 * part extra 1 x := by
  rcases lookup x with e | ⟨r,hr,rfl,e⟩
  · have hp := sub_nonneg' x (Or.inl rfl)
    have ht : 0 ≤ part extra 1 x := List.sum_nonneg fun _ h => by
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
      exact extra_pos y
    linarith
  have tab : ∀ r ∈ rows, r.key.length = 3 →
      0 ≤ 7 * price r + part coeff 2 r.key + 2500000 * part extra 1 r.key := by
    decide +kernel
  rw [e]
  exact tab r hr hx

private theorem grouped (s : List ℕ) (hl : s.length ≤ 9) :
    0 ≤ part coeff 2 s + part coeff 3 s + 10000000 * part extra 1 s := by
  have h := List.sum_le_sum (l := s.sublistsLen 3) (f := fun _ => (0 : ℤ))
    (g := fun x => 7 * coeff x + part coeff 2 x + 2500000 * part extra 1 x)
    (fun x hx => triple x (List.length_of_sublistsLen hx))
  simp only [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate,
    smul_zero] at h
  change 0 ≤ 7 * part coeff 3 s + part (part coeff 2) 3 s +
    2500000 * part (part extra 1) 3 s at h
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

private theorem singles (s : List ℕ) :
    10000000 * part extra 1 s + (if 0 ∈ s then 53207547 else 0) ≤
    part coeff 1 s + 10000000 * (s.map tariff).sum := by
  induction s with
  | nil => simp [part]
  | cons a s ih =>
    rw [step, step, List.map_cons, List.sum_cons]
    have he (f : List ℕ → ℤ) : part (fun x => f (a::x)) 0 s = f [a] := by
      simp [part, List.sublistsLen_zero]
    rw [he, he, show 0 + 1 = (1:ℕ) from rfl]
    have hb : 10000000 * extra [a] + (if a = 0 then 53207547 else 0) ≤
        coeff [a] + 10000000 * tariff a := by
      rcases lookup [a] with e | ⟨r,hr,ha,e⟩
      · rw [e]
        simp only [extra, tariff]
        split_ifs <;> omega
      have tab : ∀ r ∈ rows, r.key.length = 1 →
          10000000 * extra r.key + (if r.key = [0] then 53207547 else 0) ≤
            price r + 10000000 * tariff (r.key.headD 0) := by decide +kernel
      have ht := tab r hr (by rw [← ha]; rfl)
      rw [← ha] at ht
      simpa [e] using ht
    by_cases h : a = 0
    · subst a
      simp only [List.mem_cons_self, ite_true] at *
      split at ih <;> omega
    simp only [List.mem_cons, or_iff_right (Ne.symm h), h, ite_false] at *
    split_ifs at * <;> omega

private theorem short (s : List ℕ) (hl : s.length ≤ 9) (hs : ∀ i ∈ s, i < 16) :
    180000000 - 10000000 * (s.map tariff).sum ≤ units s := by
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
  have ha := singles s
  have hb := grouped s hl
  have hc := sub_nonneg' s (Or.inr rfl)
  have hd := sub_nonneg' (s.map coarse) (Or.inl rfl)
  unfold part at ha hb hc hd
  split_ifs at * <;> omega


/-- For longer sequences, the logarithmic budget forces enough expensive labels. -/
private theorem long (s : List ℕ) (hs : ∀ i ∈ s, i < 16) (hl : 10 ≤ s.length)
    (hb : (s.map X08.pr).sum < 1149) : 467 ≤ (s.map tariff).sum := by
  have h : ∀ i ∈ range 16, (3460 : ℤ) ≤ 20 * tariff i + 22 * X08.pr i := by
    decide +kernel
  have h' := List.sum_le_sum (l := s) (f := fun _ => (3460:ℤ))
    (g := fun i => 20 * tariff i + 22 * X08.pr i) (fun i hi => h i (mem_range.mpr (hs i hi)))
  rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left, List.map_const',
    List.sum_replicate, nsmul_eq_mul] at h'
  have hc : (s.map fun i => (X08.pr i : ℤ)).sum = ((s.map X08.pr).sum : ℤ) := by
    simp [List.map_map, Function.comp_def]
  rw [hc] at h'
  omega

theorem units_lower {m : ℕ} (hm : m < N) (hr : rough N m) :
    180000000 - 10000000 * ((low N m).map tariff).sum ≤ units (marks N m) := by
  let s := low N m
  have hlow : ∀ i ∈ s, i < 16 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  by_cases h : s.length ≤ 9
  · rw [units_low]
    exact short s h hlow
  have hc : (s.map X08.pr).sum < 1149 := by
    have h₁ : s.Sublist (marks N m) := List.filter_sublist
    have h₂ := (List.dedup_sublist m.primeFactorsList).map (fun q => X08.pr (level N q))
    apply lt_of_le_of_lt ((h₁.map X08.pr).sum_le_sum fun _ _ => Nat.zero_le _)
    rw [marks, ((List.perm_insertionSort _ _).map X08.pr).sum_eq, List.map_map]
    exact (h₂.sum_le_sum fun _ _ => Nat.zero_le _).trans_lt (X08.rough_budget hm hr)
  have hs := long s hlow (by omega) hc
  change 180000000 - 10000000 * (s.map tariff).sum ≤ _
  linarith only [hs, M67.units_lower hm hr]


def rate (N q : ℕ) : ℝ := tariff (level N q)

theorem rate_bounds (N q : ℕ) : 0 ≤ rate N q ∧ rate N q ≤ 63 := by
  unfold rate tariff
  split_ifs <;> norm_num

/-- The signed weight retains the full constant term. -/
theorem pointwise (hn : threshold ≤ N) (hp : p ∈ survivors N) :
    18 - (∑ q ∈ latePrimes N with q ∣ N-p, rate N q) ≤ W N (N-p) := by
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
  rw [W, ite_eq_left hr, le_div_iff₀ (by norm_num), sub_mul]
  unfold rate
  norm_num
  rw [mul_comm (∑ _ ∈ _, _)]
  exact_mod_cast sub_le_iff_le_add.mp hu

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


theorem reciprocal (hn : threshold ≤ N) :
    (∑ q ∈ latePrimes N, rate N q / ((q : ℝ)-1)) ≤ 30.91152 := by
  have h1 : below N 1 < 0.18769 := by
    apply certificate hn 1 (by decide) (21/200) (by decide +kernel) (by norm_num [Sift.ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h2 : below N 2 < 0.31704 := by
    apply certificate hn 2 (by decide) (239/2000) (by decide +kernel) (by norm_num [Sift.ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h3 : below N 3 < 0.43529 := by
    apply certificate hn 3 (by decide) (269/2000) (by decide +kernel) (by norm_num [Sift.ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h4 : below N 4 < 0.49482 := by
    apply certificate hn 4 (by decide) (571/4000) (by decide +kernel) (by norm_num [Sift.ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h5 : below N 5 < 0.55596 := by
    apply certificate hn 5 (by decide) (607/4000) (by decide +kernel) (by norm_num [Sift.ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h7 : below N 7 < 0.7473 := by
    apply certificate hn 7 (by decide) (147/800) (by decide +kernel) (by norm_num [Sift.ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have h10 : below N 10 < 0.83952 := by
    apply certificate hn 10 (by decide) (403/2000) (by decide +kernel) (by norm_num [Sift.ordinary])
    all_goals norm_num [sum_range_succ, Nat.factorial]
  have eq : (∑ q ∈ latePrimes N, rate N q / ((q : ℝ)-1)) =
      9 * (∑ q ∈ latePrimes N, 1 / ((q:ℝ)-1)) +
      22 * below N 1 + 9 * below N 2 + below N 3 + 3 * below N 4 +
      17 * below N 5 + below N 7 + below N 10 := by
    simp only [below, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    unfold rate tariff
    generalize level N q = i
    by_cases h : i < 10
    · interval_cases i <;> norm_num <;> ring
    · split_ifs <;> first | omega | (push_cast; ring)
  rw [eq]
  linarith only [h1,h2,h3,h4,h5,h7,h10,late_mass_lt hn]

open Y15 Selberg
private def D₀ (N : ℕ) := ⌊(N:ℝ) ^ (0.352:ℝ)⌋₊

private theorem D_bounds (hn : threshold ≤ N) :
    2 ≤ D₀ N ∧ 0.35199 * log N ≤ log (D₀ N) ∧ log (D₀ N) ≤ 0.352 * log N := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hl := Sector.at_tower hn
  have hd : 2 ≤ D₀ N := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, rpow_def_of_pos hN]
    exact le_trans (by linarith only [hl]) (add_one_le_exp _)
  have hd' : (2:ℝ) ≤ D₀ N := by exact_mod_cast hd
  have hp : (0:ℝ) < D₀ N := by linarith only [hd']
  have hu : (N:ℝ) ^ (0.352:ℝ) ≤ 2 * D₀ N := by
    unfold D₀ at hd' ⊢
    linarith only [Nat.lt_floor_add_one ((N:ℝ) ^ (0.352:ℝ)), hd']
  have h₁ := log_le_log (rpow_pos_of_pos hN _) hu
  have h₂ := log_le_log hp (Nat.floor_le (rpow_pos_of_pos hN (0.352:ℝ)).le)
  rw [log_rpow hN, log_mul (by norm_num) hp.ne'] at h₁
  rw [log_rpow hN] at h₂
  exact ⟨hd, by linarith only [h₁, hl, log_two_lt_d9], h₂⟩


private theorem main_term (hn : threshold ≤ N) (he : Even N) :
    (N : ℝ) / G N (Cut.low N) (D₀ N) ≤ 112.63 * H N := by
  let z := Cut.low N
  have hb : 0.01 ≤ ordinary := by norm_num [ordinary]
  have hz : 3 ≤ z := R51.three_le_z hn hb
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hl]
  have hN : 0 < N := lt_trans (by decide) (above hn)
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have ha : 0 < K13.A N z := prod_pos fun p h =>
    inv_pos.mpr (sub_pos.mpr (a_mem_Ioo he (mem_filter.mp h).2).2)
  obtain ⟨hd,hd',_⟩ := D_bounds hn
  have hd1 : 1 ≤ D₀ N := by omega
  have hu : log z ≤ ordinary * log N + 1 := (R51.log_z hn hb).2
  have hz0 : 0 ≤ log z := log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  have hg : K13.A N z * 0.806 ≤ G N z (D₀ N) := by
    let t := log (D₀ N) - K13.L N z + 0.043 * log N
    have hgap : 0.2209 * log N ≤ t := by
      unfold t
      unfold ordinary at hu
      linarith only [hd',M68.first N (show 2 ≤ z by omega),hu,hl]
    have ht : 0 < t := lt_of_lt_of_le (by positivity) hgap
    have htop : log z + 25 ≤ 0.08704 * log N := by
      unfold ordinary at hu
      linarith only [hu,hl]
    have hret : 0.806 ≤ 1 - ((log z)^2 + 50 * log z + (0.043*log N)^2) / t^2 := by
      rw [le_sub_comm, div_le_iff₀ (pow_pos ht 2)]
      linarith only [pow_le_pow_left₀ (by positivity) htop 2,
        pow_le_pow_left₀ (by positivity) hgap 2, sq_nonneg (log N)]
    refine (mul_le_mul_of_nonneg_left hret ha.le).trans
      (F15.cantelli he hd (by positivity : 0 < 0.043 * log N) ht ?_)
    rw [F14.variance he]
    exact mul_le_mul_of_nonneg_left (F13.variance_bound N hz) ha.le
  let v := Q11.density ((primes z).erase 2)
  have hv : 0 ≤ v := Q11.density_nonneg _ fun p h => (mem_filter.mp (mem_of_mem_erase h)).2
  have hb0 : 0 < ordinary := by norm_num [ordinary]
  have hf : v * log N ≤ 0.774/ordinary := F16.density_bound_div hn hz hb (R51.log_z hn hb).1
  have hs : (v * log N * ordinary)^2 ≤ 112.63 * 0.8713 * 0.806 * ordinary^2 :=
    (pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hb0).mp hf) 2).trans (by norm_num [ordinary])
  have hprod : 0.8713 ≤ CN N * K13.A N z * v^2 := G13.product_lower_strong hN he hz
  apply R54.main_term hn he hd1
  apply le_of_mul_le_mul_right _ (show 0 < 0.8713*0.806*ordinary^2 by positivity)
  change (log N)^2 * _ ≤ 112.63 * CN N * G N z (D₀ N) * _
  linarith only [mul_le_mul_of_nonneg_right hprod
      (show 0 ≤ (log N)^2*0.806*ordinary^2 by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ CN N*K13.A N z*0.806 by positivity),
    mul_le_mul_of_nonneg_left hg (show 0 ≤ 112.63 * CN N * 0.8713*0.806*ordinary^2 by positivity)]

/-- A single divisor row. The complementary quotient may be composite. -/
theorem row {d : ℕ} (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ d)
    (hq : q ∈ latePrimes N) :
    (((survivors N).filter fun p => q ∣ N-p).card : ℝ) ≤
      ((N/q : ℕ) : ℝ) / G N (Cut.low N) d + (Cut.low N + Selberg.norm N d (Cut.low N)^2) := by
  obtain ⟨pq,hz,_⟩ := F18.mem_late.mp hq
  let z := Cut.low N
  let s := (survivors N).filter fun p => q ∣ N-p
  let u := s.filter fun p => z ≤ p
  let v := Selberg.plan he hd z
  let f := fun p : ℕ => (N-p)/q
  have data (p : ℕ) (hp : p ∈ u) :
      p ∈ K05.base N z ∧ z ≤ p ∧ q * f p = N-p := by
    obtain ⟨hs,hp'⟩ := mem_filter.mp hp
    obtain ⟨h,hq'⟩ := mem_filter.mp hs
    rw [R55.survivors_eq hn] at h
    exact ⟨h,hp',Nat.mul_div_cancel' hq'⟩
  have sub : s ⊆ u ∪ range z := by
    intro p hp
    by_cases h : z ≤ p
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    exact mem_union_right _ (mem_range.mpr (lt_of_not_ge h))
  have hc : s.card ≤ u.card + z :=
    (card_le_card sub).trans ((card_union_le _ _).trans (by rw [card_range]))
  have hu : (u.card : ℝ) ≤ ∑ t ∈ Ioc 0 (N/q),
      Quadratic.test N q t v.family v.weight ^ 2 := by
    have heq : (u.card:ℝ) = ∑ _ ∈ u, (1:ℝ) := by simp
    rw [heq]
    apply sum_le_sum_of_injOn f
    · intro a ha b hb hab
      obtain ⟨ha,_,ea⟩ := data a ha
      obtain ⟨hb,_,eb⟩ := data b hb
      have h1 := (mem_filter.mp (mem_filter.mp ha).1).2.1
      have h2 := (mem_filter.mp (mem_filter.mp hb).1).2.1
      rw [hab] at ea
      omega
    · intro t ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      obtain ⟨h,_,e⟩ := data p hp
      have hm := (mem_filter.mp (mem_filter.mp h).1).2.1
      exact mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left (e.symm ▸ (zero_lt_one.trans hm)),
        Nat.div_le_div_right (Nat.sub_le _ _)⟩
    · intro p hp
      obtain ⟨h,hp',e⟩ := data p hp
      obtain ⟨hpool,hr⟩ := mem_filter.mp h
      obtain ⟨hlt,hpr⟩ := mem_filter.mp (mem_filter.mp hpool).1
      rw [Quadratic.test, sum_eq_single_of_mem ∅ v.empty]
      · simp [Quadratic.hit, v.unit]
      intro t ht hne
      obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hne
      have ha' := v.allowed t ht ha
      obtain ⟨ha0,hap⟩ := mem_filter.mp ha'
      apply ite_eq_right
      intro hit
      rcases hit a ha with hdiv | hmod
      · exact hr a ha' (e ▸ dvd_mul_of_dvd_right hdiv q)
      · have hh := (Q10.dvd_sub_iff_modEq (e.le.trans (Nat.sub_le _ _))).mpr hmod
        rw [e,Nat.sub_sub_self (mem_range.mp hlt).le] at hh
        exact ((mem_range.mp ha0).trans_le hp').ne
          ((Nat.prime_dvd_prime_iff_eq hap hpr).mp hh)
    · exact fun _ _ _ => sq_nonneg _
  have slope : ∀ a ∈ primes z, ¬ a ∣ q := by
    intro a ha h
    exact ((mem_range.mp (mem_filter.mp ha).1).trans_le hz).ne
      ((Nat.prime_dvd_prime_iff_eq (mem_filter.mp ha).2 pq).mp h)
  have hh := le_of_abs_le (G18.test_Ioc_error q he hd z 0 (N/q) slope)
  rw [Nat.sub_zero] at hh
  have h' : (s.card : ℝ) ≤ (u.card : ℝ) + z := by exact_mod_cast hc
  have h'' := hu.trans (sub_le_iff_le_add'.mp hh)
  change (s.card : ℝ) ≤ ((N/q : ℕ) : ℝ) / G N z d + ((z:ℝ) + Selberg.norm N d z^2)
  linarith only [h',h'']

private theorem endpoint (hn : threshold ≤ N) (he : Even N) (hq : q ∈ latePrimes N) :
    (q:ℝ) * (Cut.low N + Selberg.norm N (D₀ N) (Cut.low N)^2) ≤ H N / 10^150 := by
  let z := Cut.low N
  obtain ⟨pq,_,hq'⟩ := F18.mem_late.mp hq
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast pq.pos
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hl]
  have hqL : log q < 0.2945 * log N := by
    rw [← log_rpow hN]
    exact log_lt_log hq0 (Nat.lt_ceil.mp hq')
  obtain ⟨hd,hd',hu⟩ := D_bounds hn
  have hd0 : 0 < (D₀ N:ℝ) := by exact_mod_cast (show 0 < D₀ N by omega)
  have hz0 : 0 < (z:ℝ) := by
    have hz : 3 ≤ z := R51.three_le_z hn (by norm_num [ordinary])
    exact_mod_cast (show 0 < z by omega)
  have hzL : log z ≤ ordinary * log N + 1 := (R51.log_z hn (by norm_num [ordinary])).2
  have h : Selberg.norm N (D₀ N) z ≤ (D₀ N:ℝ) * (1 + log N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add_right (show log (D₀ N) ≤ log N by linarith only [hu,hp]) 1) hd0.le)
    refine le_trans ?_ (Y09.aggregate (D := D₀ N) (T := family z (D₀ N))
      (fun _ hs _ h => all_prime hs h) (fun _ hs => (mem_family.mp hs).2))
    exact sum_le_sum fun _ hs => mul_le_of_le_one_left (by positivity) (weight_le he hs)
  have hz' : (z:ℝ) ≤ ((D₀ N:ℝ) * (1 + log N))^2 := by
    apply (log_le_log_iff hz0 (by positivity)).mp
    rw [log_pow, log_mul hd0.ne' (by positivity), Nat.cast_ofNat]
    unfold ordinary at hzL
    linarith only [hzL,hd',hl, log_nonneg (show 1 ≤ 1 + log N by linarith)]
  refine (mul_le_mul_of_nonneg_left (add_le_add hz'
    (pow_le_pow_left₀ (by unfold Selberg.norm; positivity) h 2)) hq0.le).trans ?_
  refine le_trans ?_ (Sector.tiny_bound hn)
  rw [← two_mul, Sector.tiny]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hq0.ne' (by positivity), log_mul (by norm_num) (by positivity),
    log_pow, log_mul hd0.ne' (by positivity), log_div hN.ne' (by positivity), log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hu,hqL,hl,Sector.log_cut hl,log_two_lt_d9]

theorem row_upper (hn : threshold ≤ N) (he : Even N) (hq : q ∈ latePrimes N) :
    (((survivors N).filter fun p => q ∣ N-p).card : ℝ) ≤ 112.631 * H N / ((q:ℝ)-1) := by
  have hp : (1:ℝ) < q := by exact_mod_cast (F18.mem_late.mp hq).1.one_lt
  have hq0 := zero_lt_one.trans hp
  have hd : 1 ≤ D₀ N := le_trans (by decide) (D_bounds hn).1
  have hH := P13.hpos (above hn)
  refine (row hn he hd hq).trans (le_trans (b := 112.631 * H N / (q:ℝ)) ?_
    (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)))
  have h := div_le_div_of_nonneg_right (Nat.cast_div_le (m:=N) (n:=q))
    (G_pos he hd (Cut.low N)).le
  rw [div_right_comm (N:ℝ)] at h
  rw [le_div_iff₀ hq0]
  linarith only [(le_div_iff₀ hq0).mp h,main_term hn he,endpoint hn he hq,hH]

/-- Total charge for the distinct low factors of one complement. -/
def debitSum (N p : ℕ) := ∑ q ∈ latePrimes N with q ∣ N-p, rate N q

theorem debit_total (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ survivors N, debitSum N p) ≤ 3481.596 * H N := by
  have hH := P13.hpos (above hn)
  calc
    _ = ∑ q ∈ latePrimes N, rate N q *
        (((survivors N).filter fun p => q ∣ N-p).card : ℝ) := by
      simp only [debitSum, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ q ∈ latePrimes N, rate N q * (112.631 * H N / ((q:ℝ)-1)) :=
      sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (row_upper hn he hq) (rate_bounds N q).1
    _ = 112.631 * H N * ∑ q ∈ latePrimes N, rate N q / ((q:ℝ)-1) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (reciprocal hn) hH.le,hH]

/-- Interpolate the constant term with the absolute loss bound on long words. -/
theorem negative_le (hn : threshold ≤ N) (hp : p ∈ survivors N) :
    max (-W N (N-p)) 0 ≤ 0.961376 * debitSum N p := by
  have hw : -448.0270755 ≤ W N (N-p) := by
    rw [W, ite_eq_left (mem_filter.mp hp).2]
    exact M67.combined_lower hp
  have ht : 18 - debitSum N p ≤ W N (N-p) := pointwise hn hp
  apply max_le
  · linarith only [hw,ht]
  · exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => (rate_bounds _ _).1)

/-- A uniform bound on the entire negative part, before cleaning or sector removal. -/
theorem negative_total (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ survivors N, max (-W N (N-p)) 0) ≤ 3347.13 * H N := by
  refine (sum_le_sum (fun p hp => negative_le hn hp)).trans ?_
  rw [← mul_sum]
  linarith only [debit_total hn he,P13.hpos (above hn)]

theorem gain_upper (hn : threshold ≤ N) (he : Even N) :
    Thin.gain N ≤ 3347.13 * H N := by
  refine le_trans ?_ (negative_total hn he)
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hp => F01.core_subset_survivors N (mem_filter.mp hp).1)
    (fun _ _ _ => le_max_right _ _)

/-- Keep the positive contribution of each rough survivor in the specified set. -/
theorem subset_lower (hn : threshold ≤ N) (he : Even N) {s : Finset ℕ}
    (hs : s ⊆ survivors N) :
    max (-3347.13 * H N) (18 * (s.card:ℝ) - 3481.596 * H N) ≤ ∑ p ∈ s, W N (N-p) := by
  apply max_le
  · have h : ∑ p ∈ s, -W N (N-p) ≤ 3347.13 * H N := by
      refine (sum_le_sum fun p _ => le_max_left (-W N (N-p)) 0).trans ?_
      exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => le_max_right _ _)).trans
        (negative_total hn he)
    rw [sum_neg_distrib] at h
    linarith only [h]
  · have h : ∑ p ∈ s, (18 - debitSum N p) ≤ ∑ p ∈ s, W N (N-p) :=
      sum_le_sum fun p hp => pointwise hn (hs hp)
    have hd : ∑ p ∈ s, debitSum N p ≤ 3481.596 * H N :=
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
        sum_nonneg fun _ _ => (rate_bounds _ _).1)).trans (debit_total hn he)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h
    linarith only [h,hd]

theorem clean_lower (hn : threshold ≤ N) (he : Even N) :
    max (-3347.13 * H N)
      (18 * (((Exceptions.clean N).filter fun p => rough N (N-p)).card : ℝ) - 3481.596 * H N)
      ≤ ∑ p ∈ Exceptions.clean N, W N (N-p) := by
  rw [← sum_filter_of_ne (p := fun p => rough N (N-p))]
  · apply subset_lower hn he
    intro p hp
    obtain ⟨hc,hr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hc).1,hr.1,
      (Exceptions.conditions hc hr).2.2.1⟩,hr⟩
  · intro p _ h
    exact by_contra fun hr => h (by simp [W,hr])

theorem core_lower (hn : threshold ≤ N) (he : Even N) :
    max (-3347.13 * H N) (18 * ((core N).card:ℝ) - 3481.596 * H N) ≤
      ∑ p ∈ core N, W N (N-p) :=
  subset_lower hn he (F01.core_subset_survivors N)

theorem original_lower (hn : threshold ≤ N) (he : Even N) :
    max (-3347.13 * H N) (18 * ((survivors N).card:ℝ) - 3481.596 * H N) ≤
      sumAP N (small N ordinary) (combined N) := by
  rw [on_pool]
  refine (subset_lower hn he (Subset.refl (survivors N))).trans_eq ?_
  exact sum_filter_of_ne fun p _ h => by_contra fun hr => h (by simp [W,hr])

theorem floor_original (hn : threshold ≤ N) (he : Even N) :
    -3347.13 * H N ≤ sumAP N (small N ordinary) (combined N) :=
  (le_max_left _ _).trans (original_lower hn he)

/-- A sufficient first moment inequality for any requested error. -/
theorem pooled_of_debits (hn : threshold ≤ N) {e : ℝ}
    (h : (R - 18 * e) * H N + (∑ p ∈ survivors N, debitSum N p) ≤
      18 * ((survivors N).card:ℝ)) : Joint.Pooled N e := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [full_lower, on_pool]
  have ht : (∑ p ∈ survivors N, (18 - debitSum N p)) ≤ ∑ p ∈ survivors N, W N (N-p) :=
    sum_le_sum fun _ hp => pointwise hn hp
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at ht
  refine le_trans ?_ (sum_filter_of_ne (p := fun p => rough N (N-p)) (fun p _ hp =>
    by_contra fun hr => hp (by simp [W,hr]))).le
  unfold survivors at h ht
  linarith only [h,ht]

theorem pooled (hn : threshold ≤ N) (he : Even N) : Joint.Pooled N 191.2 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [full_lower]
  exact (mul_le_mul_of_nonneg_right (by norm_num [R] : R - 18 * 191.2 ≤ -3347.13)
    (P13.hpos (above hn)).le).trans (floor_original hn he)

end Article169.J14a
