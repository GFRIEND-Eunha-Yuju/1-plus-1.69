import Article169.Pricing

/-! Upper bounds for individual factors and vanishing charges at high ranks. -/
set_option autoImplicit false
open scoped Classical

namespace Article169.U19
open Tables Angle Pricing

/-- Remove one occurrence of q. Every other occurrence still pays the roughness bound. -/
theorem rough_factor_log_lt {N m q i : ℕ} (hm : m < N) (hr : rough N m)
    (hi : m.primeFactorsList.length = i) (hq : q ∈ m.primeFactors) :
    Real.log q / Real.log N + ((i : ℝ) - 1) * (100 / 1149) < 1 := by
  have hmpos : 0 < m := lt_trans Nat.zero_lt_one hr.1
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hr.1.trans hm)
  have hlt : Real.log m < Real.log N :=
    Real.log_lt_log (by exact_mod_cast hmpos) (by exact_mod_cast hm)
  have hmem := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq
  have hperm := List.perm_cons_erase hmem
  have hlen : (m.primeFactorsList.erase q).length + 1 = i :=
    hperm.length_eq.symm.trans hi
  let f (r : ℕ) := Real.log (r : ℝ)
  have hsum : Real.log m = f q + ((m.primeFactorsList.erase q).map f).sum := by
    have hp : (m.primeFactorsList.map (fun r : ℕ => (r : ℝ))).prod = (m : ℝ) := by
      rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList hmpos.ne']
    have hnz : ∀ x ∈ m.primeFactorsList.map (fun r : ℕ => (r : ℝ)), x ≠ 0 := by
      intro x hx
      obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hx
      exact_mod_cast (Nat.pos_of_mem_primeFactorsList hr').ne'
    rw [← hp, Real.log_list_prod hnz, List.map_map]
    exact (hperm.map f).sum_eq.trans (by rw [List.map_cons, List.sum_cons])
  have hb := List.length_nsmul_le_sum ((m.primeFactorsList.erase q).map f)
    (100 / 1149 * Real.log N) (by
      intro x hx
      obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hx
      exact (le_div_iff₀ hlog).mp (hr.2 r
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.mem_of_mem_erase hr'))))
  rw [List.length_map, nsmul_eq_mul] at hb
  rw [← hlen, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    ← lt_sub_iff_add_lt, div_lt_iff₀ hlog]
  change f q < _
  linarith only [hb, hsum, hlt]

/-- The rank counts multiplicity, and q may be any prime divisor of the remainder. -/
theorem live_factor_log_lt {N p q i : ℕ} (hp : p ∈ live N)
    (hi : (N-p).primeFactorsList.length = i) (hq : q ∈ (N-p).primeFactors) :
    Real.log q / Real.log N + ((i : ℝ) - 1) * (100 / 1149) < 1 := by
  obtain ⟨hc,hr,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp',hpN,_⟩ := Exceptions.conditions hc hr
  exact rough_factor_log_lt (Nat.sub_lt (hp'.pos.trans hpN) hp'.pos) hr hi hq

/-- At ranks ten and eleven every prime factor lies below the first tariff cut. -/
theorem below_first_cut {N p q i : ℕ} (hp : p ∈ live N)
    (hi : (N-p).primeFactorsList.length = i) (h10 : 10 ≤ i)
    (hq : q ∈ (N-p).primeFactors) :
    Real.log q / Real.log N < 1051 / 4000 := by
  have h : (10 : ℝ) ≤ i := by exact_mod_cast h10
  linarith only [live_factor_log_lt hp hi hq, h]

/-- All tariff slots vanish, including indices outside the penalty table. -/
theorem charge_eq_zero {N p i : ℕ} (hp : p ∈ live N)
    (hi : (N-p).primeFactorsList.length = i) (h10 : 10 ≤ i) (j : ℕ) :
    charge N j (N-p) = 0 := by
  by_cases hj : j < 20
  · have hcuts : ∀ k : Fin 20, 483039600 ≤ cuts.getD k.val 0 := by decide +kernel
    have hc : (483039600 : ℝ) ≤ cuts.getD j 0 := by exact_mod_cast hcuts ⟨j,hj⟩
    have hempty : (N-p).primeFactors.filter (fun q : ℕ =>
        (cuts.getD j 0 : ℝ) / 1838400000 ≤ Real.log q / Real.log N ∧
        Real.log q / Real.log N < (cuts.getD (j+1) 0 : ℝ) / 1838400000) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem ?_
      intro q hq
      obtain ⟨hq',hl,_⟩ := Finset.mem_filter.mp hq
      linarith only [below_first_cut hp hi h10 hq', hl, hc]
    simp only [charge, hempty, Finset.card_empty, Nat.cast_zero, zero_mul, zero_div]
  · have hj' : penalties.length ≤ j := grid.2.2.2.2.1.trans_le (Nat.le_of_not_gt hj)
    simp only [charge, List.getD_eq_default penalties 0 hj', Nat.cast_zero, mul_zero, zero_div]

theorem pay_eq_zero {N p i : ℕ} (hp : p ∈ live N)
    (hi : (N-p).primeFactorsList.length = i) (h10 : 10 ≤ i) :
    pay (charge N) (N-p) = 0 :=
  Finset.sum_eq_zero fun j _ => charge_eq_zero hp hi h10 j

/-- The high-rank terms of the first group bound retain the full positive weight. -/
theorem reduced_eq {N i : ℕ} (h10 : 10 ≤ i) :
    reduced N (charge N) i =
      ∑ p ∈ (live N).filter (fun p => (N-p).primeFactorsList.length = i),
        max (W N (N-p)) 0 := by
  refine Finset.sum_congr rfl ?_
  intro p hp
  obtain ⟨hl,hi⟩ := Finset.mem_filter.mp hp
  rw [pay_eq_zero hl hi h10, sub_zero]

/-- Each tariff sum in the second group bound can be restricted to ranks below ten. -/
theorem sum_charge_eq (N j : ℕ) :
    (∑ p ∈ live N, charge N j (N-p)) =
      ∑ p ∈ (live N).filter (fun p => (N-p).primeFactorsList.length < 10),
        charge N j (N-p) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro p hp
  split
  · rfl
  · rename_i h
    exact charge_eq_zero hp rfl (Nat.le_of_not_gt h) j

end Article169.U19
