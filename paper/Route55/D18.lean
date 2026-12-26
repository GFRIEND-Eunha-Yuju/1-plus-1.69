import Route55.D02

/-! Pair debits for short words. The triple inequalities use both resolutions
of the ledger and distinguish the six unordered pairs in the first three bands. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
open scoped Classical
namespace Article169.BD18
open Finset Tables Sift Joint V20 Thin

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


/-- A reduced pair debit for lengths at most eight or at most seven.
The two occurrences in each pair are different positions in the word. -/
def debitPair (eight : Bool) : List ℕ → ℤ
  | [0,0] => if eight then 106415096 else 48113209
  | [0,1] | [1,0] => if eight then 37358490 else 28018868
  | [0,2] | [2,0] => if eight then 21509434 else 16132076
  | [1,1] => if eight then 21509437 else 1132075
  | [1,2] | [2,1] => if eight then 5660375 else 0
  | _ => 0

def cap (eight : Bool) : ℤ := if eight then 106415096 else 48113209

theorem debitPair_bounds (eight : Bool) (x : List ℕ) :
    0 ≤ debitPair eight x ∧
    debitPair eight x ≤ (if x.all (· < 3) then cap eight else 0) := by
  cases eight <;> unfold debitPair <;> split <;> simp [cap] <;> split <;> norm_num

private def pair (eight : Bool) (x : List ℕ) :=
  coeff x + coeff (x.map coarse) + debitPair eight x

private theorem pair_eq (eight : Bool) (s : List ℕ) :
    part (pair eight) 2 s =
      part coeff 2 s + part coeff 2 (s.map coarse) + part (debitPair eight) 2 s := by
  simp only [part, sub_map, List.map_map, Function.comp_def]
  rw [← List.sum_map_add, ← List.sum_map_add]
  rfl

private theorem pair_nonneg (eight : Bool) (s : List ℕ) : 0 ≤ part (pair eight) 2 s := by
  rw [pair_eq]
  refine add_nonneg (add_nonneg (sub_nonneg' s (Or.inl rfl)) (sub_nonneg' _ (Or.inl rfl))) ?_
  exact List.sum_nonneg fun _ h => by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    exact (debitPair_bounds eight y).1

private theorem certificate : ∀ r ∈ rows, r.key.length = 3 →
    0 ≤ 6 * price r + part (pair true) 2 r.key ∧
    0 ≤ 5 * price r + part (pair false) 2 r.key := by
  decide +kernel

private def copies (eight : Bool) : ℤ := if eight then 6 else 5

private theorem triple (eight : Bool) (x : List ℕ) (hx : x.length = 3) :
    0 ≤ copies eight * coeff x + part (pair eight) 2 x := by
  rcases lookup x with e | ⟨r,hr,rfl,e⟩
  · rw [e,mul_zero,zero_add]
    exact pair_nonneg eight x
  rw [e]
  cases eight
  · exact (certificate r hr hx).2
  · exact (certificate r hr hx).1

private theorem grouped (eight : Bool) (s : List ℕ) (hl : (s.length:ℤ) ≤ copies eight + 2) :
    0 ≤ part (pair eight) 2 s + part coeff 3 s := by
  have h := List.sum_le_sum (l := s.sublistsLen 3) (f := fun _ => (0 : ℤ))
    (g := fun x => copies eight * coeff x + part (pair eight) 2 x)
    (fun x hx => triple eight x (List.length_of_sublistsLen hx))
  simp only [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate,
    smul_zero] at h
  change 0 ≤ copies eight * part coeff 3 s + part (part (pair eight) 2) 3 s at h
  rw [double] at h
  norm_num only [Nat.cast_ofNat] at h
  have hp : 0 < copies eight := by cases eight <;> norm_num [copies]
  apply nonneg_of_mul_nonneg_right _ hp
  linarith only [h,mul_le_mul_of_nonneg_right hl (pair_nonneg eight s)]


private theorem singles (s : List ℕ) (hs : ∀ i ∈ s, i < 16) :
    (if 0 ∈ s then 53207547 else 0) ≤ part coeff 1 s + (s.map Duo55.fee).sum := by
  induction s with
  | nil => simp [part]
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
      simp only [List.mem_cons_self, ite_true] at *
      split at ih <;> omega
    simp only [List.mem_cons, or_iff_right (Ne.symm h), h, ite_false] at *
    split_ifs at * <;> omega

/-- Keep each pair price separate, including repeated labels. -/
def graded (eight : Bool) (s : List ℕ) : ℤ :=
  180000000 - (s.map Duo55.fee).sum - ((s.sublistsLen 2).map (debitPair eight)).sum

theorem graded_lower (eight : Bool) (s : List ℕ) (hl : s.length ≤ if eight then 8 else 7)
    (hs : ∀ i ∈ s, i < 16) : graded eight s ≤ units s := by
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
  have hlen : (s.length:ℤ) ≤ copies eight + 2 := by
    cases eight <;> norm_num [copies] at hl ⊢ <;> omega
  have hb := grouped eight s hlen
  have hc := sub_nonneg' s (Or.inr rfl)
  rw [pair_eq] at hb
  unfold graded
  unfold part at ha hb hc
  split_ifs at * <;> omega

/-- A constant debit on all early pairs. -/
def uniform (b : ℤ) (s : List ℕ) : ℤ :=
  180000000 - (s.map Duo55.fee).sum - b * ((Duo55.hits s).choose 2 : ℤ)

theorem uniform_le_graded (eight : Bool) (s : List ℕ) {b : ℤ} (hb : cap eight ≤ b) :
    uniform b s ≤ graded eight s := by
  unfold uniform graded
  apply sub_le_sub_left
  have h := List.sum_le_sum (l := s.sublistsLen 2) (f := debitPair eight)
    (g := fun x => if x.all (· < 3) then cap eight else 0)
    (fun x _ => (debitPair_bounds eight x).2)
  rw [BD02.sum_const_sublistsLen s (· < 3) 2 (cap eight)] at h
  exact h.trans (mul_le_mul_of_nonneg_right hb (Int.natCast_nonneg _))

theorem short_seven (s : List ℕ) (hl : s.length ≤ 7) (hs : ∀ i ∈ s, i < 16) :
    uniform 48113209 s ≤ units s :=
  (uniform_le_graded false s (b := 48113209) le_rfl).trans (graded_lower false s hl hs)

theorem short_eight (s : List ℕ) (hl : s.length ≤ 8) (hs : ∀ i ∈ s, i < 16) :
    uniform 106415096 s ≤ units s :=
  (uniform_le_graded true s (b := 106415096) le_rfl).trans (graded_lower true s hl hs)

theorem short (s : List ℕ) (hl : s.length ≤ 8) (hs : ∀ i ∈ s, i < 16) :
    Duo55.value s ≤ Tables.units s :=
  (uniform_le_graded true s (b := 106500000) (by decide)).trans (graded_lower true s hl hs)


end Article169.BD18
