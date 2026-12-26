import Article169.Thin

/-! Rank four with a single low mark. -/

set_option autoImplicit false
open scoped Classical

namespace Article169.F08
open Finset Real Tables

/-- Squarefreeness lets us remove the single low factor from the full factor list. -/
private theorem split_factors {N m i : ℕ} (hsq : Squarefree m) (hi : V20.low N m = [i]) :
    ∃ q s, m.primeFactorsList.Perm (q :: s) ∧ level N q = i ∧
      ∀ r ∈ s, 16 ≤ level N r := by
  rw [V20.low, marks, List.dedup_eq_self.mpr hsq.nodup_primeFactorsList] at hi
  have h := (List.perm_insertionSort (· ≤ ·) (m.primeFactorsList.map (level N))).filter (· < 16)
  rw [hi, List.filter_map] at h
  obtain ⟨q, hf, hq⟩ := List.map_eq_singleton_iff.mp h.symm.eq_singleton
  change (m.primeFactorsList.filter fun r => level N r < 16) = [q] at hf
  have hm : q ∈ m.primeFactorsList := by
    have hmem : q ∈ m.primeFactorsList.filter (fun r => level N r < 16) := by rw [hf]; simp
    exact (List.mem_filter.mp hmem).1
  have perm := List.perm_cons_erase hm
  refine ⟨q, _, perm, hq, fun r hr => ?_⟩
  by_contra! hl
  have he : r ∈ m.primeFactorsList.filter (fun r => level N r < 16) :=
    List.mem_filter.mpr ⟨List.mem_of_mem_erase hr, decide_eq_true hl⟩
  rw [hf, List.mem_singleton] at he
  exact (List.nodup_cons.mp (perm.nodup_iff.mp hsq.nodup_primeFactorsList)).1 (he ▸ hr)

/-- Three factors at or above 0.2945 leave less than 0.1195 for the low factor. -/
theorem low_label {N p : ℕ} (hp : p ∈ Thin.piece N 4 1) :
    ∃ i ≤ 1, V20.low N (N-p) = [i] := by
  obtain ⟨ha, hrank, hlow⟩ := mem_filter.mp hp
  obtain ⟨hc, hr, _⟩ := mem_filter.mp (mem_filter.mp ha).1
  obtain ⟨hp', hpN, _, _, hsq⟩ := Exceptions.conditions hc hr
  obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp hlow
  refine ⟨i, ?_, hi⟩
  by_contra! h2
  obtain ⟨q, s, perm, hq, hs⟩ := split_factors hsq hi
  have hlen : s.length = 3 := by
    rw [Thin.rank, perm.length_eq, List.length_cons] at hrank
    omega
  have hm := Nat.sub_lt (hp'.pos.trans hpN) hp'.pos
  have hpos := zero_lt_one.trans hr.1
  have hN : 0 < log N := log_pos (by exact_mod_cast hr.1.trans hm)
  have hqlog : 0.1195 * log N ≤ log q := by
    have he := Top.edge_le (by decide : 1 < 24) (show 1 < level N q by rwa [hq])
    change (((239 : ℚ) / 2000 : ℚ) : ℝ) ≤ _ at he
    push_cast at he
    exact (le_div_iff₀ hN).mp (le_trans (by norm_num) he)
  let L (r : ℕ) := log (r : ℝ)
  have hslog : 3 * (0.2945 * log N) ≤ (s.map L).sum := by
    have h := List.length_nsmul_le_sum (s.map L) (0.2945 * log N) (by
      intro x hx
      obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hx
      have he := Top.edge_le (by decide : 15 < 24) (show 15 < level N r from hs r hr')
      change (((589 : ℚ) / 2000 : ℚ) : ℝ) ≤ _ at he
      push_cast at he
      exact (le_div_iff₀ hN).mp (le_trans (by norm_num) he))
    simpa only [List.length_map, hlen, nsmul_eq_mul, Nat.cast_ofNat] using h
  have hprod : ((N-p).primeFactorsList.map fun r : ℕ => (r : ℝ)).prod = ((N-p : ℕ) : ℝ) := by
    rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList hpos.ne']
  have hnz : ∀ x ∈ (N-p).primeFactorsList.map (fun r : ℕ => (r : ℝ)), x ≠ 0 := by
    intro x hx
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hx
    exact_mod_cast (Nat.pos_of_mem_primeFactorsList hr').ne'
  have hlt : log ((N-p : ℕ) : ℝ) < log N :=
    log_lt_log (by exact_mod_cast hpos) (by exact_mod_cast hm)
  rw [← hprod, log_list_prod hnz, List.map_map] at hlt
  change ((N-p).primeFactorsList.map L).sum < log N at hlt
  rw [(perm.map L).sum_eq, List.map_cons, List.sum_cons] at hlt
  change log q + (s.map L).sum < log N at hlt
  linarith only [hN, hqlog, hslog, hlt]

theorem weight_le {N p : ℕ} (hp : p ∈ Thin.piece N 4 1) :
    W N (N-p) ≤ 3.9622642 := by
  obtain ⟨i, hle, hi⟩ := low_label hp
  have hr := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.1
  rw [W, ite_eq_left hr]
  change Joint.combined N p ≤ _
  rw [U04.combined_eq, V20.correction_single hi]
  interval_cases i <;> norm_num [V20.debit, V20.debits, List.getD]

theorem term_le (N : ℕ) :
    Thin.term N 4 1 ≤ 3.9622642 * (Thin.piece N 4 1).card := by
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ hp => weight_le hp

end Article169.F08
