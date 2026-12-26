import Route53.Ideal53

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
open scoped Classical

namespace Article169.T08
open Finset Tables Core53 Book52 Scheme53

/-- The marked rows using this precise set of prime factors. -/
def hits (N : ℕ) (t : Finset ℕ) :=
  marked.filter fun r => decide (t ∈ eligible N r.key)

/-- Every coarse row is a pair containing 101. -/
private def reserve (k : List ℕ) : ℕ :=
  if k.length = 2 ∧ 101 ∈ k then 58387598 else 0

private theorem ledger : ∀ r ∈ marked,
    (100 ≤ r.key.headD 0 → r.amp ≤ reserve r.key) ∧
    (r.key.headD 0 < 100 → r.amp + reserve (r.key.map coarse) ≤ 140377358) := by
  decide +kernel

private theorem two_keys {N : ℕ} {t : Finset ℕ} {r : Row} (hr : r ∈ hits N t) :
    let x := labels (level N) t
    let y := labels (fun p => coarse (level N p)) t
    (r.key = x ∧ r.amp + reserve y ≤ 140377358) ∨ (r.key = y ∧ r.amp ≤ reserve y) := by
  obtain ⟨hm, ht⟩ := List.mem_filter.mp hr
  have he := (mem_filter.mp (mem_filter.mp (mem_filter.mp (of_decide_eq_true ht)).1).1).2
  change labels (tag N r.key) t = r.key at he
  dsimp only
  by_cases h : 100 ≤ r.key.headD 0
  · rw [show tag N r.key = fun p => coarse (level N p) by funext p; exact ite_eq_left h] at he
    exact Or.inr ⟨he.symm, by rw [he]; exact (ledger r hm).1 h⟩
  · rw [show tag N r.key = level N by funext p; exact ite_eq_right h] at he
    refine Or.inl ⟨he.symm, ?_⟩
    have hl := (ledger r hm).2 (lt_of_not_ge h)
    rw [← he] at hl
    simpa [reserve, labels, List.mem_map] using hl

private theorem unique_keys (N : ℕ) (t : Finset ℕ) : ((hits N t).map Row.key).Nodup :=
  shape.2.1.sublist ((List.filter_sublist.trans List.filter_sublist).map Row.key)

/-- One ordinary key and one coarse key exhaust all possible matches. -/
theorem key_matches (N : ℕ) (t : Finset ℕ) :
    ((hits N t).map Row.key).Subperm
      [labels (level N) t, labels (fun p => coarse (level N p)) t] := by
  apply (unique_keys N t).subperm
  intro k hk
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact (two_keys hr).imp And.left And.left

theorem hits_le_two (N : ℕ) (t : Finset ℕ) : (hits N t).length ≤ 2 := by
  simpa using (key_matches N t).length_le

/-- Simultaneous ordinary and coarse charges share a single coefficient budget. -/
theorem amp_sum_le (N : ℕ) (t : Finset ℕ) :
    ((hits N t).map Row.amp).sum ≤ 140377358 := by
  have hl := hits_le_two N t
  have hn := unique_keys N t
  have h := fun r (hr : r ∈ hits N t) => two_keys hr
  have hmax : reserve (labels (fun p => coarse (level N p)) t) ≤ 140377358 := by
    unfold reserve
    split <;> decide
  generalize hits N t = xs at *
  match xs with
  | [] => simp
  | [r] =>
    have hr := h r (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rcases hr with hr | hr <;> omega
  | [r, s] =>
    have hr := h r (by simp)
    have hs := h s (by simp)
    have ne : r.key ≠ s.key := by simpa using hn
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rcases hr with ⟨hr, br⟩ | ⟨hr, br⟩ <;> rcases hs with ⟨hs, bs⟩ | ⟨hs, bs⟩
    · exact (ne (hr.trans hs.symm)).elim
    · omega
    · omega
    · exact (ne (hr.trans hs.symm)).elim
  | _::_::_::_ => simp at hl

/-- Absolute values may be taken before adding the signed integer coefficients. -/
theorem sum_abs_le (N : ℕ) (t : Finset ℕ) :
    ((hits N t).map fun r => |(r.amp : ℤ) * r.sign|).sum ≤ 140377358 := by
  have he : ((hits N t).map fun r => |(r.amp : ℤ) * r.sign|) =
      ((hits N t).map Row.amp).map Nat.cast := by
    rw [List.map_map]
    refine List.map_congr_left fun r hr => ?_
    have hm := (List.mem_filter.mp hr).1
    rw [abs_mul, Q12.row_abs_sign r (List.mem_filter.mp hm).1, mul_one,
      abs_of_nonneg (Int.natCast_nonneg _)]
    rfl
  rw [he, ← Nat.cast_list_sum]
  exact_mod_cast amp_sum_le N t

theorem abs_signed_le (N : ℕ) (t : Finset ℕ) :
    |Book52.total (fun r => (r.sign : ℝ)) (hits N t)| ≤ 140377358 := by
  have aux (rs : List Row) :
      |Book52.total (fun r => (r.sign : ℝ)) rs| ≤
        (((rs.map fun r => |(r.amp : ℤ) * r.sign|).sum : ℤ) : ℝ) := by
    induction rs with
    | nil => simp [Book52.total]
    | cons r rs ih =>
      simp only [Book52.total, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_abs,
        Int.cast_mul, Int.cast_natCast]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
  exact (aux _).trans (by exact_mod_cast sum_abs_le N t)

/-- The normalized signed contribution of a fixed set of marked primes. -/
theorem abs_total_le (N : ℕ) (t : Finset ℕ) :
    |Book52.total (fun r => (r.sign : ℝ)) (hits N t) / 10^7| ≤ 14.0377358 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10^7)]
  linarith only [abs_signed_le N t]

end Article169.T08
