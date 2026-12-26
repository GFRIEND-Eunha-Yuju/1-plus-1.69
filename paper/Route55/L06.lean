import Route54.T16

/-! Pointwise upper bounds for single and double marked moduli. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical

namespace Article169.BL06
open Finset Real Sift Tables Core53 Scheme53

variable {N : ℕ}

/-- The sum of the upper endpoints bounds every nonempty key, including coarse keys. -/
theorem size_cost (hn : threshold ≤ N) {k : List ℕ} (hk : k ≠ [])
    {t : Finset ℕ} (ht : t ∈ eligible N k) :
    (modulus t : ℝ) < (N : ℝ) ^ ((T16.cost T16.upper k : ℝ) / 91920000) := by
  have hc : t ∈ choices N k := (mem_filter.mp (mem_filter.mp ht).1).1
  have hm : (0 : ℝ) < modulus t := Nat.cast_pos.mpr (S06.modulus_pos hc)
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have ht' : t.Nonempty := card_pos.mp ((S06.card_choices hc).symm ▸ List.length_pos_iff.mpr hk)
  have he : labels (tag N k) t = k := (mem_filter.mp hc).2
  have hperm : (labels (tag N k) t).Perm (t.toList.map (tag N k)) :=
    List.perm_insertionSort _ _
  rw [he] at hperm
  rw [← log_lt_log_iff hm (rpow_pos_of_pos hp _), log_rpow hp,
    ← div_lt_iff₀ (log_pos hN), T16.log_eq ht, T16.cost, (hperm.map T16.upper).sum_eq,
    List.map_map, sum_map_toList, Nat.cast_sum, sum_div]
  exact sum_lt_sum_of_nonempty ht' fun _ h => (T16.tag_bounds ht h).2

private theorem endpoints : ∀ i : Fin 16,
    (T16.upper i.val : ℚ) / 91920000 = edges.getD (i.val + 1) 0 ∧
    edges.getD (i.val + 1) 0 ≤ 589 / 2000 := by
  decide +kernel

theorem upper_edge {i : ℕ} (hi : i < 16) :
    (T16.upper i : ℝ) / 91920000 = (edges.getD (i + 1) 0 : ℝ) := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (endpoints ⟨i, hi⟩).1
  push_cast at h
  exact h

theorem edge_le {i : ℕ} (hi : i < 16) :
    (edges.getD (i + 1) 0 : ℝ) ≤ 0.2945 := by
  have h := (Rat.cast_le (K := ℝ)).mpr (endpoints ⟨i, hi⟩).2
  push_cast at h
  exact h.trans (by norm_num)

/-- The next fine edge is excluded, even in the last bin. -/
theorem size_edge (hn : threshold ≤ N) {i : ℕ} (hi : i < 16)
    {t : Finset ℕ} (ht : t ∈ eligible N [i]) :
    (modulus t : ℝ) < (N : ℝ) ^ (edges.getD (i + 1) 0 : ℝ) := by
  simpa only [T16.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, upper_edge hi] using size_cost hn (by simp : [i] ≠ []) ht

theorem size (hn : threshold ≤ N) {i : ℕ} (hi : i < 16)
    {t : Finset ℕ} (ht : t ∈ Scheme53.eligible N [i]) :
    (modulus t : ℝ) ≤ (N : ℝ) ^ (0.2945 : ℝ) := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  exact (size_edge hn hi ht).le.trans (rpow_le_rpow_of_exponent_le hN.le (edge_le hi))

/-- The two upper endpoints add, including for repeated tags and coarse pairs. -/
theorem size_double_cost (hn : threshold ≤ N) {i j : ℕ}
    {t : Finset ℕ} (ht : t ∈ eligible N [i, j]) :
    (modulus t : ℝ) <
      (N : ℝ) ^ (((T16.upper i : ℝ) + T16.upper j) / 91920000) := by
  simpa only [T16.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Nat.cast_add] using size_cost hn (by simp : [i, j] ≠ []) ht

theorem size_double_edge (hn : threshold ≤ N) {i j : ℕ} (hi : i < 16) (hj : j < 16)
    {t : Finset ℕ} (ht : t ∈ eligible N [i, j]) :
    (modulus t : ℝ) <
      (N : ℝ) ^ ((edges.getD (i + 1) 0 : ℝ) + (edges.getD (j + 1) 0 : ℝ)) := by
  simpa only [add_div, upper_edge hi, upper_edge hj] using size_double_cost hn ht

theorem size_double (hn : threshold ≤ N) {i j : ℕ} (hi : i < 16) (hj : j < 16)
    {t : Finset ℕ} (ht : t ∈ eligible N [i, j]) :
    (modulus t : ℝ) < (N : ℝ) ^ (0.589 : ℝ) := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  exact (size_double_edge hn hi hj ht).trans_le (rpow_le_rpow_of_exponent_le hN.le
    ((add_le_add (edge_le hi) (edge_le hj)).trans (by norm_num)))

private theorem double_cap : ∀ r ∈ Book52.marked, r.key.length = 2 →
    T16.cost T16.upper r.key * 500 ≤ 209 * 91920000 := by
  decide +kernel

/-- Among the double marks in the ledger, the largest endpoint sum is 0.418. -/
theorem size_marked_double (hn : threshold ≤ N) {r : Row} (hr : r ∈ Book52.marked)
    (hk : r.key.length = 2) {t : Finset ℕ} (ht : t ∈ eligible N r.key) :
    (modulus t : ℝ) < (N : ℝ) ^ (0.418 : ℝ) := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hu : (T16.cost T16.upper r.key : ℝ) * 500 ≤ 209 * 91920000 := by
    exact_mod_cast double_cap r hr hk
  have hne : r.key ≠ [] := List.length_pos_iff.mp (by omega)
  exact (size_cost hn hne ht).trans_le
    (rpow_le_rpow_of_exponent_le hN.le (by linarith only [hu]))

end Article169.BL06
