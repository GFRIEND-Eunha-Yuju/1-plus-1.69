import Route55.D18

/-! Short words with a single switch charge for all occurrences of label zero.
We use the two graded pair tables from D18 and keep the exact singleton sum. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
open scoped Classical
namespace Article169.BE09
open Finset Tables BD18

-- Local forms of the ledger identities and the pair grouping from D18.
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

/-- Label zero has a smaller singleton debit at every occurrence.
The switch is accounted for separately in the queries. -/
private theorem single_exact (s : List ℕ) (hs : ∀ i ∈ s, i < 16) :
    part coeff 1 s + (s.map Duo55.fee).sum = 53207547 * (s.count 0 : ℤ) := by
  have tab : ∀ i ∈ range 16, coeff [i] + Duo55.fee i =
      (if i = 0 then 53207547 else 0) := by decide +kernel
  induction s with
  | nil => simp [part]
  | cons a s ih =>
    specialize ih (fun i hi => hs i (List.mem_cons_of_mem _ hi))
    have hb := tab a (mem_range.mpr (hs a List.mem_cons_self))
    have he : part (fun x => coeff (a::x)) 0 s = coeff [a] := by
      simp [part, List.sublistsLen_zero]
    rw [step, he, List.map_cons, List.sum_cons, show 0 + 1 = (1 : ℕ) from rfl]
    by_cases h : a = 0
    · subst a
      simp only [List.count_cons_self, Nat.cast_add, Nat.cast_one, ite_true] at hb ⊢
      omega
    · simp [h] at hb ⊢
      omega

/-- The graded pair estimate retains the entire saving on repeated zeros. -/
theorem graded_with_zero (eight : Bool) {s : List ℕ}
    (hl : s.length ≤ if eight then 8 else 7) (hs : ∀ i ∈ s, i < 16) :
    BD18.graded eight s + 53207547 * ((s.count 0 : ℤ) - (if 0 ∈ s then 1 else 0)) ≤
      Tables.units s := by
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
  have ha := single_exact s hs
  have hlen : (s.length:ℤ) ≤ copies eight + 2 := by
    cases eight <;> norm_num [copies] at hl ⊢ <;> omega
  have hb := grouped eight s hlen
  have hc := sub_nonneg' s (Or.inr rfl)
  rw [pair_eq] at hb
  unfold graded
  unfold part at ha hb hc
  split_ifs at * <;> omega

/-- The uniform debit also saves 84904 units for every early pair. -/
theorem short_with_pair_saving {s : List ℕ} (hl : s.length ≤ 8)
    (hs : ∀ i ∈ s, i < 16) :
    Duo55.value s + 53207547 * ((s.count 0 : ℤ) - (if 0 ∈ s then 1 else 0)) +
      84904 * ((Duo55.hits s).choose 2 : ℤ) ≤ Tables.units s := by
  have hp := BD18.uniform_le_graded true s (b := 106415096) le_rfl
  have hg := graded_with_zero true hl hs
  unfold BD18.uniform at hp
  unfold Duo55.value
  omega

/-- A zero after the first one forms an early pair with the first zero. -/
theorem repeated_le_pairs (s : List ℕ) :
    (s.count 0 : ℤ) - (if 0 ∈ s then 1 else 0) ≤ ((Duo55.hits s).choose 2 : ℤ) := by
  have hc : s.count 0 ≤ Duo55.hits s := by
    induction s with
    | nil => simp [Duo55.hits]
    | cons a s ih =>
      by_cases h : a = 0
      · subst a
        simpa [Duo55.hits] using ih
      · by_cases ha : a < 3 <;>
          simp [Duo55.hits, h, ha] at ih ⊢ <;> omega
  have hp : Duo55.hits s ≤ (Duo55.hits s).choose 2 + 1 := by
    generalize Duo55.hits s = n
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      omega
  split
  · omega
  · rename_i h
    rw [List.count_eq_zero.mpr h]
    omega

/-- Using one pair saving for every repeated zero improves the coefficient. -/
theorem short_stronger {s : List ℕ} (hl : s.length ≤ 8) (hs : ∀ i ∈ s, i < 16) :
    Duo55.value s + 53292451 * ((s.count 0 : ℤ) - (if 0 ∈ s then 1 else 0)) ≤
      Tables.units s := by
  have h := short_with_pair_saving hl hs
  have hp := repeated_le_pairs s
  omega

/-- The zero switch is charged once, without an ordering hypothesis. -/
theorem short {s : List ℕ} (hl : s.length ≤ 8) (hs : ∀ i ∈ s, i < 16) :
    Duo55.value s + 53207547 * ((s.count 0 : ℤ) - (if 0 ∈ s then 1 else 0)) ≤
      Tables.units s := by
  have h := short_with_pair_saving hl hs
  omega

end Article169.BE09
