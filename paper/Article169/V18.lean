import Article169.Top

/-! Counting prime factors above a logarithmic threshold, with multiplicity. -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.V18
open Tables Angle Real

/-- Each occurrence at or above the threshold costs its excess over the roughness floor. -/
def factorCount (N m : ℕ) (t : ℝ) : ℕ :=
  (m.primeFactorsList.filter fun q : ℕ => t ≤ log q / log N).length

theorem rough_budget {N m i : ℕ} (hm : m < N) (hr : rough N m)
    (hi : m.primeFactorsList.length = i) (t : ℝ) :
    (i : ℝ) * (100 / 1149) + factorCount N m t * (t - 100 / 1149) < 1 := by
  have hpos := lt_trans Nat.zero_lt_one hr.1
  have hN : 0 < log N := log_pos (by exact_mod_cast hr.1.trans hm)
  have lower (s : List ℕ) (hs : ∀ q ∈ s, q ∈ m.primeFactors) :
      ((s.length : ℝ) * (100 / 1149) +
        ((s.filter fun q : ℕ => t ≤ log q / log N).length : ℝ) * (t - 100 / 1149)) * log N ≤
        (s.map fun q : ℕ => log (q : ℝ)).sum := by
    induction s with
    | nil => simp
    | cons q s ih =>
      have h := ih fun r h => hs r (List.mem_cons_of_mem _ h)
      by_cases hq : t ≤ log q / log N
      · simp only [List.filter_cons, decide_eq_true hq, ite_true, List.length_cons,
          List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
        linarith only [h, (le_div_iff₀ hN).mp hq]
      · simp only [List.filter_cons, decide_eq_false hq, Bool.false_eq_true, ite_false,
          List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
        linarith only [h, (le_div_iff₀ hN).mp (hr.2 q (hs q List.mem_cons_self))]
  have hlt := log_lt_log (show 0 < (m : ℝ) by exact_mod_cast hpos)
    (show (m : ℝ) < N by exact_mod_cast hm)
  have prod : (m.primeFactorsList.map fun q : ℕ => (q : ℝ)).prod = (m : ℝ) := by
    rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList hpos.ne']
  have nz : ∀ x ∈ m.primeFactorsList.map (fun q : ℕ => (q : ℝ)), x ≠ 0 := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact_mod_cast (Nat.pos_of_mem_primeFactorsList hq).ne'
  rw [← prod, log_list_prod nz, List.map_map] at hlt
  rw [← hi, factorCount, ← mul_lt_mul_iff_left₀ hN, one_mul]
  exact (lower _ fun _ h => Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr h).trans_lt hlt

/-- The strict budget rules out equality even when the quotient is integral. -/
def cap (i : ℕ) (t : ℚ) : ℕ :=
  min i (⌈(1 - (i : ℚ) * (100 / 1149)) / (t - 100 / 1149)⌉₊ - 1)

theorem rough_count_le {N m i : ℕ} (hm : m < N) (hr : rough N m)
    (hi : m.primeFactorsList.length = i) {t : ℚ} (ht : 100 / 1149 < t) :
    factorCount N m t ≤ cap i t := by
  refine le_min ?_ (Nat.le_sub_one_of_lt (Nat.lt_ceil.mpr ?_))
  · exact (List.length_filter_le _ _).trans_eq hi
  · apply (lt_div_iff₀ (sub_pos.mpr ht)).mpr
    rw [lt_sub_iff_add_lt', ← Rat.cast_lt (K := ℝ)]
    push_cast
    exact rough_budget hm hr hi t

/-- At the first edge the excess is 4129 / 229800. -/
theorem first_count_le {N m i : ℕ} (hm : m < N) (hr : rough N m)
    (hi : m.primeFactorsList.length = i) :
    factorCount N m (21 / 200) ≤ cap i (21 / 200) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    rough_count_le hm hr hi (t := 21 / 200) (by norm_num)

/-- Clearing denominators at the first edge gives an integer budget. -/
theorem first_budget {N m i : ℕ} (hm : m < N) (hr : rough N m)
    (hi : m.primeFactorsList.length = i) :
    20000 * i + 4129 * factorCount N m (21 / 200) < 229800 := by
  have h : 20000 * (i : ℝ) + 4129 * (factorCount N m (21 / 200) : ℝ) < 229800 := by
    linarith only [rough_budget hm hr hi (21 / 200)]
  exact_mod_cast h

/-- Equality at a positive edge belongs to the higher band. -/
theorem le_level_iff {N q j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 24) :
    j ≤ level N q ↔ (edges.getD j 0 : ℝ) ≤ log q / log N := by
  cases j with
  | zero => omega
  | succ j =>
    refine ⟨Top.edge_le (Nat.lt_of_succ_le hj'), fun h => ?_⟩
    unfold level
    apply le_trans (Finset.card_range (j + 1)).symm.le
    apply Finset.card_le_card
    intro k hk
    have hkj := Finset.mem_range.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hkj.trans_le hj'), le_trans ?_ h⟩
    have hk' : k + 1 < edges.length := by rw [bands.1]; omega
    have hj'' : j + 1 < edges.length := by rw [bands.1]; omega
    rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hj'']
    rcases (Nat.le_of_lt_succ hkj).eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact_mod_cast (List.pairwise_iff_getElem.mp bands.2.1 _ _ hk' hj''
        (Nat.succ_lt_succ hlt)).le

theorem edge_gt_floor {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 24) :
    100 / 1149 < edges.getD j 0 := by
  have h0 : 0 < edges.length := by rw [bands.1]; decide
  have h : j < edges.length := by rw [bands.1]; omega
  rw [List.getD_eq_getElem _ _ h]
  exact List.pairwise_iff_getElem.mp bands.2.1 0 j h0 h hj

def bandCount (N m j : ℕ) : ℕ :=
  (m.primeFactorsList.filter fun q => j ≤ level N q).length

theorem bandCount_eq {j : ℕ} (N m : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 24) :
    bandCount N m j = factorCount N m (edges.getD j 0) := by
  simp only [bandCount, factorCount, le_level_iff hj hj']

theorem rough_band_le {N m i j : ℕ} (hm : m < N) (hr : rough N m)
    (hi : m.primeFactorsList.length = i) (hj : 1 ≤ j) (hj' : j ≤ 24) :
    bandCount N m j ≤ cap i (edges.getD j 0) := by
  rw [bandCount_eq N m hj hj']
  exact rough_count_le hm hr hi (edge_gt_floor hj hj')

theorem rank10_band1 {N m : ℕ} (hm : m < N) (hr : rough N m)
    (hi : m.primeFactorsList.length = 10) : bandCount N m 1 ≤ 7 :=
  (rough_band_le hm hr hi (j := 1) (by decide) (by decide)).trans (by decide +kernel)

theorem rank9_band15 {N m : ℕ} (hm : m < N) (hr : rough N m)
    (hi : m.primeFactorsList.length = 9) : bandCount N m 15 ≤ 1 :=
  (rough_band_le hm hr hi (j := 15) (by decide) (by decide)).trans (by decide +kernel)

/-- On live remainders, squarefreeness makes the sorted marks count all occurrences. -/
theorem live_marks_eq {N p : ℕ} (hp : p ∈ live N) (j : ℕ) :
    ((marks N (N-p)).filter (j ≤ ·)).length = bandCount N (N-p) j := by
  obtain ⟨hc, hr, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, _, _, _, hsq⟩ := Exceptions.conditions hc hr
  rw [marks, List.dedup_eq_self.mpr hsq.nodup_primeFactorsList,
    ((List.perm_insertionSort (· ≤ ·) _).filter _).length_eq, List.filter_map, List.length_map]
  rfl

theorem live_marks_le {N p i j : ℕ} (hp : p ∈ live N)
    (hi : (N-p).primeFactorsList.length = i) (hj : 1 ≤ j) (hj' : j ≤ 24) :
    ((marks N (N-p)).filter (j ≤ ·)).length ≤ cap i (edges.getD j 0) := by
  rw [live_marks_eq hp]
  obtain ⟨hc, hr, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpr, hpN, _⟩ := Exceptions.conditions hc hr
  exact rough_band_le (Nat.sub_lt (hpr.pos.trans hpN) hpr.pos) hr hi hj hj'

theorem live_rank10_band1 {N p : ℕ} (hp : p ∈ live N)
    (hi : (N-p).primeFactorsList.length = 10) :
    ((marks N (N-p)).filter (1 ≤ ·)).length ≤ 7 :=
  (live_marks_le hp hi (j := 1) (by decide) (by decide)).trans (by decide +kernel)

theorem live_rank9_band15 {N p : ℕ} (hp : p ∈ live N)
    (hi : (N-p).primeFactorsList.length = 9) :
    ((marks N (N-p)).filter (15 ≤ ·)).length ≤ 1 :=
  (live_marks_le hp hi (j := 15) (by decide) (by decide)).trans (by decide +kernel)

/-- The first tariff cut is edge 15. From rank ten onward it cannot be reached. -/
theorem live_high_band15 {N p i : ℕ} (hp : p ∈ live N)
    (hi : (N-p).primeFactorsList.length = i) (h10 : 10 ≤ i) :
    ((marks N (N-p)).filter (15 ≤ ·)).length = 0 := by
  rw [live_marks_eq hp, bandCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  have h := U19.below_first_cut hp hi h10 (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq)
  have he : ((edges.getD 15 0 : ℚ) : ℝ) = 1051 / 4000 := by
    change ((1051 / 4000 : ℚ) : ℝ) = _
    norm_num
  simpa only [decide_eq_true_eq, le_level_iff (j := 15) (by decide) (by decide), he] using
    (not_le.mpr h)

end Article169.V18
