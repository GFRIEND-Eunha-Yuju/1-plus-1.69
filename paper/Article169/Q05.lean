import Article169.Truncation

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.Q05
open Article169.Tables

/-- A rough remainder below N has at most eleven prime factors, counting multiplicity. -/
theorem rough_length {N m : ℕ} (hN : 4 ≤ N) (hm : m < N) (hr : rough N m) :
    m.primeFactorsList.length ≤ 11 := by
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hmpos : 0 < m := lt_trans Nat.zero_lt_one hr.1
  let factors := m.primeFactorsList.map (fun p : ℕ ↦ (p : ℝ))
  have hprod : factors.prod = (m : ℝ) := by
    unfold factors
    rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList hmpos.ne']
  have hnz : ∀ x ∈ factors, x ≠ 0 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact_mod_cast (Nat.pos_of_mem_primeFactorsList hp).ne'
  have hsum : (m.primeFactorsList.length : ℝ) * (100 / 1149 * Real.log N) ≤ Real.log m := by
    rw [← hprod, Real.log_list_prod hnz]
    have bound := List.length_nsmul_le_sum (factors.map Real.log) (100 / 1149 * Real.log N)
      (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (le_div_iff₀ hlog).mp (hr.2 p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)))
    simpa only [factors, List.length_map, nsmul_eq_mul] using bound
  have hlt : Real.log m < Real.log N :=
    Real.log_lt_log (by exact_mod_cast hmpos) (by exact_mod_cast hm)
  by_contra! h
  have h12 : (12 : ℝ) ≤ m.primeFactorsList.length :=
    by exact_mod_cast (show 12 ≤ m.primeFactorsList.length by omega)
  have hmul := mul_le_mul_of_nonneg_right h12 (show 0 ≤ 100 / 1149 * Real.log N by positivity)
  linarith only [hmul, hsum, hlt, hlog]

/-- Sorting the levels of the distinct prime factors preserves the same bound. -/
theorem marks_length {N m : ℕ} (hN : 4 ≤ N) (hm : m < N) (hr : rough N m) :
    (marks N m).length ≤ 11 := by
  rw [marks, List.length_insertionSort, List.length_map]
  exact (List.dedup_sublist m.primeFactorsList).length_le.trans (rough_length hN hm hr)

end Article169.Q05
