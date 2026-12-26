import Article169.Top

/-! Integer lower costs for all logarithmic bands, independent of rank. -/

set_option autoImplicit false
open scoped Classical

namespace Article169.X08
open Tables Angle Real

def pr (i : ℕ) : ℕ :=
  [100,120,137,154,164,174,191,211,224,227,231,252,263,277,293,301,338,361,379,396,
    413,430,448,459,473].getD i 0

theorem pr_mono (i j : ℕ) (hij : i ≤ j) (hj : j < 25) : pr i ≤ pr j := by
  have h : ∀ a b : Fin 25, a.val ≤ b.val → pr a.val ≤ pr b.val := by decide +kernel
  exact h ⟨i, hij.trans_lt hj⟩ ⟨j, hj⟩ hij

/-- The table rounds each scaled lower endpoint down. -/
theorem pr_spec {i : ℕ} (hi : i < 25) :
    (pr i : ℚ) ≤ 1149 * edges.getD i 0 ∧ 1149 * edges.getD i 0 < (pr i : ℚ) + 1 := by
  have h : ∀ j : Fin 25, (pr j.val : ℚ) ≤ 1149 * edges.getD j.val 0 ∧
      1149 * edges.getD j.val 0 < (pr j.val : ℚ) + 1 := by decide +kernel
  exact h ⟨i, hi⟩

theorem level_lt (N q : ℕ) : level N q < 25 := by
  unfold level
  exact lt_of_le_of_lt (Finset.card_filter_le _ _) (by simp)

theorem price {N m q : ℕ} (hm : m < N) (hr : rough N m) (hq : q ∈ m.primeFactors) :
    (pr (level N q) : ℝ) * log N ≤ 1149 * log q := by
  have hN : 0 < log N := log_pos (by exact_mod_cast hr.1.trans hm)
  have hl := level_lt N q
  have he : ((edges.getD (level N q) 0 : ℚ) : ℝ) ≤ log q / log N := by
    cases e : level N q with
    | zero =>
      change (((100 : ℚ) / 1149 : ℚ) : ℝ) ≤ _
      push_cast
      exact hr.2 q hq
    | succ j => exact Top.edge_le (by omega : j < 24) (by omega)
  have hc : (pr (level N q) : ℝ) ≤ 1149 * ((edges.getD (level N q) 0 : ℚ) : ℝ) := by
    exact_mod_cast (pr_spec hl).1
  rw [← le_div_iff₀ hN, mul_div_assoc]
  exact hc.trans (mul_le_mul_of_nonneg_left he (by norm_num))

/-- Counting each prime factor with its multiplicity still fits the strict budget. -/
theorem rough_budget {N m : ℕ} (hm : m < N) (hr : rough N m) :
    (m.primeFactorsList.map (fun q => pr (level N q))).sum < 1149 := by
  have hpos := lt_trans Nat.zero_lt_one hr.1
  have hN : 0 < log N := log_pos (by exact_mod_cast hr.1.trans hm)
  have hlt : log m < log N := log_lt_log (by exact_mod_cast hpos) (by exact_mod_cast hm)
  have prod : (m.primeFactorsList.map fun q : ℕ => (q : ℝ)).prod = (m : ℝ) := by
    rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList hpos.ne']
  have nz : ∀ x ∈ m.primeFactorsList.map (fun q : ℕ => (q : ℝ)), x ≠ 0 := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact_mod_cast (Nat.pos_of_mem_primeFactorsList hq).ne'
  rw [← prod, log_list_prod nz, List.map_map] at hlt
  have hs : (m.primeFactorsList.map fun q => (pr (level N q) : ℝ) * log N).sum ≤
      (m.primeFactorsList.map fun q : ℕ => 1149 * log (q : ℝ)).sum :=
    List.sum_le_sum fun _ h => price hm hr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr h)
  rw [List.sum_map_mul_right, List.sum_map_mul_left] at hs
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_ofNat, Nat.cast_list_sum, List.map_map, ← mul_lt_mul_iff_left₀ hN]
  exact hs.trans_lt (mul_lt_mul_of_pos_left hlt (by norm_num))

/-- On the live set the complement is squarefree, so sorting preserves the full rank. -/
theorem budget {N p : ℕ} (hp : p ∈ live N) :
    (marks N (N-p)).length = (N-p).primeFactorsList.length ∧
    (∀ i ∈ marks N (N-p), i < 25) ∧
    ((marks N (N-p)).map pr).sum < 1149 := by
  obtain ⟨hc, hr, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp', hpN, _, _, hsq⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hp'.pos.trans hpN) hp'.pos
  have perm := List.perm_insertionSort (· ≤ ·) ((N-p).primeFactorsList.map (level N))
  rw [marks, List.dedup_eq_self.mpr hsq.nodup_primeFactorsList,
    perm.length_eq, List.length_map, (perm.map pr).sum_eq, List.map_map]
  refine ⟨rfl, ?_, rough_budget hm hr⟩
  intro i hi
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hi)
  exact level_lt N q

end Article169.X08
