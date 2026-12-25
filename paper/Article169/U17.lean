import Article169.Joint

/-! Product bounds for the nineteen nonzero tariff slots. -/
noncomputable section
open scoped Classical
namespace Article169.U17
open Tables Pricing Angle Finset

def largeFactors (N m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun q ↦ 1051 / 4000 ≤ Real.log q / Real.log N

/-- Four distinct factors above the cutoff would have product greater than N. -/
theorem largeFactors_card {N m : ℕ} (hm : m < N) : (largeFactors N m).card ≤ 3 := by
  by_cases hz : m = 0
  · simp [hz, largeFactors]
  let s := largeFactors N m
  have hp : ∀ q ∈ s, Nat.Prime q :=
    fun _ h ↦ Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hd : (∏ q ∈ s, q) ∣ m :=
    (Q10.forall_dvd_iff_prod_dvd s m hp).mp fun _ h ↦
      (Nat.mem_primeFactors.mp (mem_filter.mp h).1).2.1
  have hprod := (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd).trans_lt hm
  have hpos : 0 < ∏ q ∈ s, q := prod_pos fun q h ↦ (hp q h).pos
  have hn : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hne : ∀ q ∈ s, (q : ℝ) ≠ 0 := fun q h ↦ by exact_mod_cast (hp q h).ne_zero
  have hsum : (∑ _q ∈ s, (1051 : ℝ) / 4000) < 1 := by
    calc
      _ ≤ ∑ q ∈ s, Real.log q / Real.log N := sum_le_sum fun _ h ↦ (mem_filter.mp h).2
      _ < 1 := by
        rw [← sum_div, ← Real.log_prod hne, ← Nat.cast_prod, div_lt_one hn]
        exact Real.log_lt_log (by exact_mod_cast hpos) (by exact_mod_cast hprod)
  rw [sum_const, nsmul_eq_mul] at hsum
  change s.card ≤ 3
  by_contra! h
  have h4 : (4 : ℝ) ≤ s.card := by exact_mod_cast (show 4 ≤ s.card by omega)
  linarith only [h4, hsum]

def segment (N m i : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun q ↦
    (cuts.getD i 0 : ℝ) / 1838400000 ≤ Real.log q / Real.log N ∧
    Real.log q / Real.log N < (cuts.getD (i + 1) 0 : ℝ) / 1838400000

private theorem cut_mono {i j : ℕ} (h : i ≤ j) (hj : j < 20) :
    (cuts.getD i 0 : ℝ) / 1838400000 ≤ (cuts.getD j 0 : ℝ) / 1838400000 := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hi' : i < cuts.length := by rw [grid.1]; omega
  have hj' : j < cuts.length := by rw [grid.1]; omega
  rw [List.getD_eq_getElem cuts 0 hi', List.getD_eq_getElem cuts 0 hj']
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Nat.cast_le.mpr (List.pairwise_iff_getElem.mp grid.2.1 i j hi' hj' hlt).le

theorem segment_subset (N m : ℕ) {i : ℕ} (hi : i < 20) :
    segment N m i ⊆ largeFactors N m := by
  intro q hq
  obtain ⟨h, hl, _⟩ := mem_filter.mp hq
  have first : (1051 : ℝ) / 4000 = (cuts.getD 0 0 : ℝ) / 1838400000 := by
    change _ = ((483039600 : ℕ) : ℝ) / 1838400000
    norm_num
  exact mem_filter.mpr ⟨h, first.le.trans ((cut_mono (Nat.zero_le i) hi).trans hl)⟩

theorem segment_card {N m i : ℕ} (hm : m < N) (hi : i < 20) :
    (segment N m i).card ≤ 3 :=
  (card_le_card (segment_subset N m hi)).trans (largeFactors_card hm)

private theorem separated (N m : ℕ) {i j : ℕ} (h : i < j) (hj : j < 19) :
    Disjoint (segment N m i) (segment N m j) := by
  refine disjoint_left.mpr fun _ hi' hj' ↦ ?_
  exact (mem_filter.mp hi').2.2.not_ge
    ((cut_mono h (by omega)).trans (mem_filter.mp hj').2.1)

/-- Half-open intervals count a factor at most once across all active slots. -/
theorem sum_segment_card {N m : ℕ} (hm : m < N) :
    (∑ i ∈ range 19, (segment N m i).card) ≤ 3 := by
  have hd : (↑(range 19) : Set ℕ).PairwiseDisjoint (segment N m) := by
    intro i hi j hj h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact separated N m hlt (mem_range.mp hj)
    · exact (separated N m hgt (mem_range.mp hi)).symm
  rw [← card_biUnion hd]
  refine (card_le_card ?_).trans (largeFactors_card hm)
  intro q hq
  obtain ⟨i, hi, h⟩ := mem_biUnion.mp hq
  exact segment_subset N m ((mem_range.mp hi).trans (by decide)) h

private theorem penalty_le {i : ℕ} (hi : i < 19) :
    (penalties.getD i 0 : ℝ) ≤ 15849056 := by
  have h : penalties.getD i 0 ≤ penalties.getD 0 0 := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact le_rfl
    have hi' : i < penalties.length := by rw [grid.2.2.2.2.1]; omega
    have h0 := hpos.trans hi'
    rw [List.getD_eq_getElem penalties 0 hi', List.getD_eq_getElem penalties 0 h0]
    exact List.pairwise_iff_getElem.mp grid.2.2.2.2.2 0 i h0 hi' hpos
  change penalties.getD i 0 ≤ 15849056 at h
  exact_mod_cast h

theorem charge_le {N m i : ℕ} (hm : m < N) (hi : i < 20) :
    charge N i m ≤ 3 * (penalties.getD i 0 : ℝ) / 10^7 := by
  change ((segment N m i).card : ℝ) * _ / _ ≤ _
  have hc : ((segment N m i).card : ℝ) ≤ 3 := by exact_mod_cast segment_card hm hi
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
    (by norm_num)

/-- The three factors share a single budget at the maximum tariff. -/
theorem total_charge_le {N m : ℕ} (hm : m < N) :
    (∑ i ∈ range 19, charge N i m) ≤ 47547168 / 10^7 := by
  have hc : (∑ i ∈ range 19, ((segment N m i).card : ℝ)) ≤ 3 := by
    exact_mod_cast sum_segment_card hm
  calc
    _ ≤ ∑ i ∈ range 19, ((segment N m i).card : ℝ) * 15849056 / 10^7 := by
      refine sum_le_sum fun i hi ↦ ?_
      change ((segment N m i).card : ℝ) * _ / _ ≤ _
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (penalty_le (mem_range.mp hi)) (Nat.cast_nonneg _))
        (by norm_num)
    _ ≤ _ := by
      rw [← sum_div, ← sum_mul]
      linarith only [hc]

theorem pay_le {N m : ℕ} (hm : m < N) :
    pay (charge N) m ≤ 47547168 / 10^7 := by
  unfold pay
  rw [sum_range_succ, Joint.zero_charge, add_zero]
  exact total_charge_le hm

private theorem sub_lt_of_live {N p : ℕ} (hp : p ∈ live N) : N - p < N := by
  obtain ⟨hc, hr, _⟩ := mem_filter.mp hp
  obtain ⟨hpr, hlt, _⟩ := Exceptions.conditions hc hr
  exact Nat.sub_lt (hpr.pos.trans hlt) hpr.pos

/-- Cardinality bound for each charge sum in the second clause of Joint.Groups. -/
theorem live_charge_le (N : ℕ) {i : ℕ} (hi : i < 19) :
    (∑ p ∈ live N, charge N i (N - p)) ≤
      ((live N).card : ℝ) * (3 * (penalties.getD i 0 : ℝ) / 10^7) := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ hp ↦ charge_le (sub_lt_of_live hp) (by omega)

theorem live_total_le (N : ℕ) :
    (∑ i ∈ range 19, ∑ p ∈ live N, charge N i (N - p)) ≤
      ((live N).card : ℝ) * (47547168 / 10^7) := by
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ hp ↦ total_charge_le (sub_lt_of_live hp)

end Article169.U17
