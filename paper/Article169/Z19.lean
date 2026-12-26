import Article169.Five

/-! Delete unpaid charges before estimating the three cumulative progressions. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
open scoped Classical
namespace Article169.Z19
open Tables Angle Pricing Finset V19

/-- Only strictly positive live terms can pay a charge. -/
def active (N : ℕ) : Finset ℕ :=
  (live N).filter fun q => 0 < W N (N-q) ∧ (N-q).primeFactorsList.length ≤ 7

def activeWeight (N q : ℕ) : ℝ := if q ∈ active N then 1 else 0

theorem active_subset (N : ℕ) : active N ⊆ live N := filter_subset _ _

/-- A live term itself supplies the small lower bound on N needed for the rank bound. -/
theorem rank_le_seven {N q : ℕ} (hq : q ∈ live N) (hw : 0 < W N (N-q)) :
    (N-q).primeFactorsList.length ≤ 7 := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hq
  obtain ⟨hp,hl,_⟩ := Exceptions.conditions hc hr
  have hq2 := hp.two_le
  have hm := hr.1
  have hu := Q05.rough_length (by omega : 4 ≤ N) (Nat.sub_lt (hp.pos.trans hl) hp.pos) hr
  by_contra! h
  by_cases h₁ : (N-q).primeFactorsList.length = 11
  · exact hw.not_ge (Top.nonpositive hq h₁)
  have hs : units (marks N (N-q)) ≤ 0 :=
    (Five.units_bound hq (by omega) (by omega)).trans (by decide)
  apply hw.not_ge
  rw [W, ite_eq_left hr]
  exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hs) (by norm_num)

theorem mem_active {N q : ℕ} :
    q ∈ active N ↔ q ∈ live N ∧ 0 < W N (N-q) := by
  rw [active, mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,rank_le_seven h.1 h.2⟩⟩

private theorem live_pool (N : ℕ) : live N ⊆ Sift.pool N := by
  intro q hq
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hr.1, (Exceptions.conditions hc hr).2.2.1⟩

private theorem moduli {N q : ℕ} (hq : q ∈ live N) (k : ℕ) :
    (interval N (primes N) 0 k).filter (fun r => q ≡ N [MOD r]) =
      U18.band N (N-q) 0 k := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hq
  obtain ⟨hp,hl,_⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hp.pos.trans hl) hp.pos
  ext r
  simp only [interval, U18.band, mem_filter, ← Q10.dvd_sub_iff_modEq hl.le]
  constructor
  · rintro ⟨⟨hpr,hb⟩,hd⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hpr).2,hd,(Nat.sub_pos_of_lt hl).ne'⟩,hb⟩
  rintro ⟨hf,hb⟩
  obtain ⟨hpr,hd,hz⟩ := Nat.mem_primeFactors.mp hf
  exact ⟨⟨mem_filter.mpr ⟨mem_range.mpr
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd).trans_lt hm),hpr⟩,hb⟩,hd⟩

/-- Transpose incidence on any live subset with the original half-open endpoints. -/
theorem prefixAP_weighted {N : ℕ} {s : Finset ℕ} {w : ℕ → ℝ} (hs : s ⊆ live N)
    (hw : ∀ q ∉ s, w q = 0) (k : ℕ) :
    prefixAP N w k = ∑ q ∈ s, ((U18.band N (N-q) 0 k).card : ℝ) * w q := by
  unfold prefixAP Sift.ap
  rw [sum_comm, ← sum_subset (hs.trans (live_pool N)) (by
    intro q _ hq
    simp [hw q hq])]
  refine sum_congr rfl fun q hq => ?_
  rw [← sum_filter, moduli (hs hq), sum_const, nsmul_eq_mul]

theorem prefixAP_active (N k : ℕ) :
    prefixAP N (activeWeight N) k =
      ∑ q ∈ active N, ((U18.band N (N-q) 0 k).card : ℝ) := by
  rw [prefixAP_weighted (w := activeWeight N) (active_subset N) (fun q hq => ite_eq_right hq)]
  exact sum_congr rfl fun q hq => by simp only [activeWeight, ite_eq_left hq, mul_one]

/-- The three coefficients are the successive drops in the tariff. -/
def bill (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  (prefixAP N w 1 * 5660377 + prefixAP N w 5 * 2264151 +
    prefixAP N w 19 * 7924528) / 10^7

theorem bill_eq {N : ℕ} {s : Finset ℕ} {w : ℕ → ℝ} (hs : s ⊆ live N)
    (hw : ∀ q ∉ s, w q = 0) :
    bill N w = ∑ q ∈ s, pay (charge N) (N-q) * w q := by
  simp only [bill, prefixAP_weighted hs hw, sum_mul, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun q _ => ?_
  rw [V19.pay_eq_three]
  ring

theorem payment_eq_three (N : ℕ) :
    (∑ q ∈ active N, pay (charge N) (N-q)) = bill N (activeWeight N) := by
  rw [bill_eq (w := activeWeight N) (active_subset N) (fun q hq => ite_eq_right hq)]
  exact sum_congr rfl fun q hq => by simp only [activeWeight, ite_eq_left hq, mul_one]

theorem charge_eq_three (N : ℕ) :
    (∑ i ∈ range 19, ∑ q ∈ active N, charge N i (N-q)) =
      (prefixAP N (activeWeight N) 1 * 5660377 + prefixAP N (activeWeight N) 5 * 2264151 +
        prefixAP N (activeWeight N) 19 * 7924528) / 10^7 := by
  rw [sum_comm]
  simpa only [pay, sum_range_succ (n := 19), Joint.zero_charge, add_zero, bill]
    using payment_eq_three N

/-- The exact reduction in each cumulative incidence count. -/
theorem prefixAP_gap (N k : ℕ) :
    prefixAP N (U20.liveWeight N) k - prefixAP N (activeWeight N) k =
      ∑ q ∈ live N \ active N, ((U18.band N (N-q) 0 k).card : ℝ) := by
  rw [prefixAP_weighted (w := U20.liveWeight N) (Subset.refl (live N))
    (fun q hq => ite_eq_right hq), prefixAP_active, sum_sdiff_eq_sub (active_subset N)]
  congr 1
  exact sum_congr rfl fun q hq => by simp only [U20.liveWeight, ite_eq_left hq, mul_one]

theorem prefixAP_le (N k : ℕ) :
    prefixAP N (activeWeight N) k ≤ prefixAP N (U20.liveWeight N) k := by
  rw [← sub_nonneg, prefixAP_gap]
  exact sum_nonneg fun _ _ => Nat.cast_nonneg _

private theorem pay_nonneg (N m : ℕ) : 0 ≤ pay (charge N) m :=
  sum_nonneg fun i _ => charge_nonneg N i m

theorem fees_gap (N : ℕ) :
    Five.fees N - bill N (activeWeight N) =
      ∑ q ∈ live N \ active N, pay (charge N) (N-q) := by
  change bill N (U20.liveWeight N) - _ = _
  rw [bill_eq (w := U20.liveWeight N) (Subset.refl (live N)) (fun q hq => ite_eq_right hq),
    ← payment_eq_three, sum_sdiff_eq_sub (active_subset N)]
  congr 1
  exact sum_congr rfl fun q hq => by simp only [U20.liveWeight, ite_eq_left hq, mul_one]

private theorem deleted_iff {N q : ℕ} :
    q ∈ live N \ active N ↔ q ∈ live N ∧ W N (N-q) ≤ 0 := by
  rw [mem_sdiff, mem_active]
  exact ⟨fun h => ⟨h.1,le_of_not_gt (fun hw => h.2 ⟨h.1,hw⟩)⟩,
    fun h => ⟨h.1,fun ha => h.2.not_gt ha.2⟩⟩

/-- Deletion improves the bill strictly exactly when a removed prime carried a fee. -/
theorem fees_lt_iff (N : ℕ) :
    bill N (activeWeight N) < Five.fees N ↔
      ∃ q ∈ live N, W N (N-q) ≤ 0 ∧ 0 < pay (charge N) (N-q) := by
  rw [← sub_pos, fees_gap, sum_pos_iff_of_nonneg (fun _ _ => pay_nonneg _ _)]
  simp only [deleted_iff, and_assoc]

/-- Overpayment still present after deletion. -/
def excess (N q : ℕ) : ℝ :=
  max (pay (charge N) (N-q) - V17.positive N (N-q)) 0

/-- On a deleted term the entire tariff is already included in the saving. -/
theorem saving_eq (N : ℕ) :
    V17.saving N = (Five.fees N - bill N (activeWeight N)) +
      ∑ q ∈ active N, excess N q := by
  have hd : (∑ q ∈ live N \ active N, excess N q) =
      ∑ q ∈ live N \ active N, pay (charge N) (N-q) := by
    refine sum_congr rfl fun q hq => ?_
    rw [excess, V17.positive, max_eq_right (deleted_iff.mp hq).2, sub_zero,
      max_eq_left (pay_nonneg _ _)]
  rw [fees_gap, ← hd, sum_sdiff_eq_sub (active_subset N), sub_add_cancel]
  rfl

theorem total_eq (N : ℕ) :
    Five.total N = (∑ i ∈ Ico 3 8, reduced N (charge N) i) +
      bill N (activeWeight N) - ∑ q ∈ active N, excess N q := by
  rw [Five.total, saving_eq]
  ring

theorem total_le_three (N : ℕ) :
    Five.total N ≤ (∑ i ∈ Ico 3 8, reduced N (charge N) i) +
      (prefixAP N (activeWeight N) 1 * 5660377 + prefixAP N (activeWeight N) 5 * 2264151 +
        prefixAP N (activeWeight N) 19 * 7924528) / 10^7 := by
  rw [total_eq]
  exact sub_le_self _ (sum_nonneg fun _ _ => le_max_right _ _)

end Article169.Z19
