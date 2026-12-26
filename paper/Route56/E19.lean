import Route55.D18

/-! The switch for label zero is charged once. On short words its repeated
allowances and the slack on all-zero triples finance a smaller pair debit.
We also keep the contribution of the positive four-letter row. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
open scoped Classical
namespace Article169.BE19
open Finset Tables Sift Joint V20 Thin

-- The subsequence identities follow J14a, M69 and D18.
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


/-- The debit on two zeroes is reduced by one switch allowance. -/
def debitPair : List ℕ → ℤ
  | [0,0] => 53207549
  | [0,1] | [1,0] => 37358490
  | [0,2] | [2,0] => 21509434
  | [1,1] => 21509437
  | [1,2] | [2,1] => 5660375
  | _ => 0

theorem debitPair_bounds (x : List ℕ) :
    0 ≤ debitPair x ∧ debitPair x ≤ (if x.all (· < 3) then 53207549 else 0) := by
  unfold debitPair
  split <;> simp
  split <;> norm_num

private def zeros (s : List ℕ) := (s.filter (· == 0)).length

private theorem debit_eq (s : List ℕ) :
    part (BD18.debitPair true) 2 s =
      part debitPair 2 s + 53207547 * ((zeros s).choose 2 : ℤ) := by
  unfold part zeros
  rw [← BD02.sum_const_sublistsLen, ← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have hl := List.length_of_sublistsLen hx
  match x with
  | [a,b] =>
    by_cases h : a = 0 ∧ b = 0
    · obtain ⟨rfl,rfl⟩ := h
      decide +kernel
    have hn : [a,b].all (· == 0) = false := by simpa using h
    rw [hn, ite_eq_right (by decide : false ≠ true), add_zero]
    unfold BD18.debitPair
    split <;> simp_all [debitPair]
  | [] | [_] | _::_::_::_ => simp at hl

private def pair (x : List ℕ) :=
  coeff x + coeff (x.map coarse) + BD18.debitPair true x

private theorem pair_eq (s : List ℕ) :
    part pair 2 s =
      part coeff 2 s + part coeff 2 (s.map coarse) + part (BD18.debitPair true) 2 s := by
  simp only [part, sub_map, List.map_map, Function.comp_def]
  rw [← List.sum_map_add, ← List.sum_map_add]
  rfl

private theorem pair_nonneg (s : List ℕ) : 0 ≤ part pair 2 s := by
  rw [pair_eq]
  refine add_nonneg (add_nonneg (sub_nonneg' s (Or.inl rfl)) (sub_nonneg' _ (Or.inl rfl))) ?_
  exact List.sum_nonneg fun _ h => by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    exact (BD18.debitPair_bounds true y).1

/-- Zero triples have substantial slack even when the other triples are tight. -/
private theorem triple (x : List ℕ) (hx : x.length = 3) :
    (if x.all (· == 0) then 319245288 else 0) ≤ 6 * coeff x + part pair 2 x := by
  have cert : ∀ r ∈ rows, r.key.length = 3 →
      (if r.key.all (· == 0) then 319245288 else 0) ≤ 6 * price r + part pair 2 r.key := by
    decide +kernel
  rcases lookup x with e | ⟨r,hr,rfl,e⟩
  · split
    · rename_i h
      match x with
      | [a,b,c] =>
        simp at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        decide +kernel
      | [] | [_] | [_,_] | _::_::_::_::_ => simp at hx
    · rw [e,mul_zero,zero_add]
      exact pair_nonneg x
  rw [e]
  exact cert r hr hx

private theorem grouped (s : List ℕ) (hl : s.length ≤ 8) :
    319245288 * ((zeros s).choose 3 : ℤ) ≤ 6 * (part pair 2 s + part coeff 3 s) := by
  have h := List.sum_le_sum (l := s.sublistsLen 3)
    (f := fun x => if x.all (· == 0) then (319245288 : ℤ) else 0)
    (g := fun x => 6 * coeff x + part pair 2 x)
    (fun x hx => triple x (List.length_of_sublistsLen hx))
  rw [BD02.sum_const_sublistsLen, List.sum_map_add, List.sum_map_mul_left] at h
  change 319245288 * ((zeros s).choose 3 : ℤ) ≤
    6 * part coeff 3 s + part (part pair 2) 3 s at h
  rw [double] at h
  norm_num only [Nat.cast_ofNat] at h
  have hb : (s.length : ℤ) ≤ 8 := by omega
  linarith only [h, mul_le_mul_of_nonneg_right hb (pair_nonneg s)]

private theorem singles (s : List ℕ) (hs : ∀ i ∈ s, i < 16) :
    53207547 * (zeros s : ℤ) ≤ part coeff 1 s + (s.map Duo55.fee).sum := by
  induction s with
  | nil => simp [part, zeros]
  | cons a s ih =>
    specialize ih (fun i hi => hs i (List.mem_cons_of_mem _ hi))
    have he : part (fun x => coeff (a::x)) 0 s = coeff [a] := by
      simp [part, List.sublistsLen_zero]
    rw [step, he, List.map_cons, List.sum_cons, show 0 + 1 = (1:ℕ) from rfl]
    have hb : (if a = 0 then 53207547 else 0) ≤ coeff [a] + Duo55.fee a := by
      have tab : ∀ i ∈ range 16, (if i = 0 then 53207547 else 0) ≤
          coeff [i] + Duo55.fee i := by decide +kernel
      exact tab a (mem_range.mpr (hs a List.mem_cons_self))
    by_cases h : a = 0
    · subst a
      simp [zeros] at ih hb ⊢
      omega
    · simp [zeros, h] at ih hb ⊢
      omega

/-- For z zeroes, the switch is used once, and the remaining z-1 allowances
and the all-zero triples pay for one allowance on every pair of zeroes. -/
private theorem refund (s : List ℕ) (hl : s.length ≤ 8) :
    6 * ((if 0 ∈ s then 53207547 else 0) + 53207547 * ((zeros s).choose 2 : ℤ)) ≤
      6 * (53207547 * (zeros s : ℤ)) + 319245288 * ((zeros s).choose 3 : ℤ) := by
  have hz : zeros s ≤ 8 := (List.length_filter_le _ _).trans hl
  have he : 0 ∈ s ↔ 0 < zeros s := by
    simp [zeros, List.length_pos_iff, List.filter_eq_nil_iff]
  simp only [he]
  generalize zeros s = z at *
  interval_cases z <;> decide +kernel

/-- The four-letter row is counted with multiplicity of positions. -/
def quad (s : List ℕ) : ℤ :=
  ((s.sublistsLen 4).map fun x => if x == [0,0,0,1] then (30150000 : ℤ) else 0).sum

theorem quad_nonneg (s : List ℕ) : 0 ≤ quad s := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  split <;> decide

private theorem quad_le (s : List ℕ) : quad s ≤ part coeff 4 s := by
  apply List.sum_le_sum
  intro x hx
  split
  · rename_i h
    have e := eq_of_beq h
    subst x
    decide +kernel
  · exact nonneg (Or.inr (List.length_of_sublistsLen hx))

/-- A label-dependent debit for two distinct positions. -/
def graded (s : List ℕ) : ℤ :=
  180000000 - (s.map Duo55.fee).sum - ((s.sublistsLen 2).map debitPair).sum

theorem graded_quad_lower (s : List ℕ) (hl : s.length ≤ 8) (hs : ∀ i ∈ s, i < 16) :
    graded s + quad s ≤ units s := by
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
  have hc := quad_le s
  have hd := refund s hl
  rw [pair_eq, debit_eq] at hb
  unfold graded
  unfold part at ha hb hc
  split_ifs at * <;> omega

theorem graded_lower (s : List ℕ) (hl : s.length ≤ 8) (hs : ∀ i ∈ s, i < 16) :
    graded s ≤ units s :=
  (le_add_of_nonneg_right (quad_nonneg s)).trans (graded_quad_lower s hl hs)

theorem uniform_le_graded (s : List ℕ) {b : ℤ} (hb : 53207549 ≤ b) :
    BD18.uniform b s ≤ graded s := by
  unfold BD18.uniform graded
  apply sub_le_sub_left
  have h := List.sum_le_sum (l := s.sublistsLen 2) (f := debitPair)
    (g := fun x => if x.all (· < 3) then 53207549 else 0)
    (fun x _ => (debitPair_bounds x).2)
  rw [BD02.sum_const_sublistsLen s (· < 3) 2 53207549] at h
  exact h.trans (mul_le_mul_of_nonneg_right hb (Int.natCast_nonneg _))

theorem short_eight (s : List ℕ) (hl : s.length ≤ 8) (hs : ∀ i ∈ s, i < 16) :
    BD18.uniform 53207549 s ≤ units s :=
  (uniform_le_graded s le_rfl).trans (graded_lower s hl hs)

end Article169.BE19
