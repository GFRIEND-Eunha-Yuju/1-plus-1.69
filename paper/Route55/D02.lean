import Route55.Duo55

/-! Filtering fixed-length sublists preserves the order and multiplicity of the chosen positions. -/
set_option autoImplicit false

namespace Article169.BD02

variable {α β : Type*}

/-- A sublist passes the test exactly when all its entries survive the filter. -/
theorem filter_sublistsLen (s : List α) (p : α → Bool) (k : ℕ) :
    (s.sublistsLen k).filter (fun x => x.all p) = (s.filter p).sublistsLen k := by
  induction s generalizing k with
  | nil => cases k <;> simp
  | cons a s ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.sublistsLen_succ_cons, List.filter_append, List.filter_map]
      cases h : p a <;> simp [h, Function.comp_def, ih]

/-- Count positions, including distinct occurrences of equal entries. -/
theorem length_filter_sublistsLen (s : List α) (p : α → Bool) (k : ℕ) :
    ((s.sublistsLen k).filter (fun x => x.all p)).length = (s.filter p).length.choose k := by
  rw [filter_sublistsLen, List.length_sublistsLen]

/-- A zero contribution outside the filter can be removed before summing. -/
theorem sum_map_ite [AddMonoid β] (s : List α) (p : α → Bool) (w : α → β) :
    (s.map (fun x => if p x then w x else 0)).sum = ((s.filter p).map w).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => cases h : p a <;> simp [h, ih]

/-- Filter the input before summing any weight over the surviving sublists. -/
theorem sum_all_sublistsLen [AddMonoid β] (s : List α) (p : α → Bool) (k : ℕ)
    (w : List α → β) :
    ((s.sublistsLen k).map (fun x => if x.all p then w x else 0)).sum =
      (((s.filter p).sublistsLen k).map w).sum := by
  rw [sum_map_ite _ (fun x : List α => x.all p) w, filter_sublistsLen]

/-- A constant weight contributes once for each choice of surviving positions. -/
theorem sum_const_sublistsLen [CommSemiring β] (s : List α) (p : α → Bool) (k : ℕ)
    (c : β) :
    ((s.sublistsLen k).map (fun x => if x.all p then c else 0)).sum =
      c * ((s.filter p).length.choose k : β) := by
  rw [sum_all_sublistsLen s p k (fun _ => c), List.map_const', List.sum_replicate,
    List.length_sublistsLen, nsmul_eq_mul, mul_comm]

/-- Each pair in the first three bands contributes the same extra debit. -/
theorem pair_extra (s : List ℕ) :
    ((s.sublistsLen 2).map (fun x => if x.all (· < 3) then (106500000 : ℤ) else 0)).sum =
      106500000 * ((Duo55.hits s).choose 2 : ℤ) :=
  sum_const_sublistsLen s (· < 3) 2 (106500000 : ℤ)

end Article169.BD02
