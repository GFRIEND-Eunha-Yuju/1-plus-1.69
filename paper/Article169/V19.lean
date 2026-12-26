import Article169.TopRank

/-! Partial summation for the initial angular charge. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
open scoped Classical
namespace Article169.V19
open Tables Pricing Angle Sift Finset U18

def tariff (i : ℕ) : ℝ := (penalties.getD i 0 : ℝ) / 10^7

/-- The tariff drops to zero at the chosen right endpoint. -/
def delta (j i : ℕ) : ℝ :=
  tariff i - if i + 1 < j then tariff (i + 1) else 0

theorem delta_nonneg {i j : ℕ} (hj : j ≤ 20) : 0 ≤ delta j i := by
  apply sub_nonneg.mpr
  split
  · rename_i h
    have hb : i + 1 < penalties.length := by rw [grid.2.2.2.2.1]; omega
    have ha : i < penalties.length := by omega
    unfold tariff
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (List.pairwise_iff_getElem.mp grid.2.2.2.2.2 i (i+1) ha hb (by omega))) (by positivity)
  · unfold tariff
    positivity

/-- Finite Abel summation, including the terminal prefix and the empty sum. -/
theorem summation_by_parts (x w : ℕ → ℝ) (j : ℕ) :
    (∑ i ∈ range j, x i * w i) =
    ∑ i ∈ range j, (∑ k ∈ range (i+1), x k) *
      (w i - if i+1 < j then w (i+1) else 0) := by
  let t (k : ℕ) := (∑ i ∈ range k, x i) * (if k < j then w k else 0)
  rw [← sub_eq_zero, ← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range j, (t (i+1) - t i) := by
      refine sum_congr rfl fun i hi => ?_
      simp only [t, ite_eq_left (mem_range.mp hi), sum_range_succ]
      ring
    _ = 0 := by rw [sum_range_sub]; simp [t]

private theorem endpoint_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ 20) :
    endpoint i ≤ endpoint j := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  have hb : j < cuts.length := by rw [grid.1]; omega
  have ha := h.trans hb
  unfold endpoint
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (List.pairwise_iff_getElem.mp grid.2.1 i j ha hb h).le) (by positivity)

def interval (N : ℕ) (s : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  s.filter fun r =>
    endpoint a ≤ Real.log r / Real.log N ∧ Real.log r / Real.log N < endpoint b

theorem nested (N : ℕ) (s : Finset ℕ) {i j : ℕ} (h : i ≤ j) (hj : j ≤ 20) :
    interval N s 0 i ⊆ interval N s 0 j := by
  intro r hr
  obtain ⟨hs,hl,hu⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨hs,hl,hu.trans_le (endpoint_mono h hj)⟩

private theorem sum_intervals (N : ℕ) (s : Finset ℕ) (f : ℕ → ℝ) {j : ℕ} (hj : j ≤ 20) :
    (∑ i ∈ range j, ∑ r ∈ interval N s i (i+1), f r) =
      ∑ r ∈ interval N s 0 j, f r := by
  induction j with
  | zero =>
    rw [range_zero, sum_empty]
    symm
    refine sum_eq_zero fun r hr => ?_
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hr
    exact (hu.not_ge hl).elim
  | succ j ih =>
    rw [sum_range_succ, ih (by omega)]
    simp only [interval, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    have h₀ := endpoint_mono (Nat.zero_le j) (by omega)
    have h₁ := endpoint_mono (Nat.le_succ j) hj
    split_ifs <;> grind

/-- Count each distinct prime factor once in each containing prefix. -/
theorem initial_charge_eq (N m : ℕ) {j : ℕ} (hj : j ≤ 20) :
    (∑ i ∈ range j, charge N i m) =
      ∑ i ∈ range j, ((U18.band N m 0 (i+1)).card : ℝ) * delta j i := by
  let x (i : ℕ) := ((segment N m i).card : ℝ)
  have hx (i : ℕ) : charge N i m = x i * tariff i := by
    rw [charge_eq, tariff, ← mul_div_assoc]
  simp_rw [hx]
  rw [summation_by_parts]
  refine sum_congr rfl fun i hi => ?_
  have h := sum_intervals N m.primeFactors (fun _ => 1) ((mem_range.mp hi).trans_le hj)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact congrArg (· * delta j i) h

/-- Progression mass over the single interval from cut zero to cut k. -/
def prefixAP (N : ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ interval N (primes N) 0 k, ap N w r

theorem prefixAP_eq (N : ℕ) (w : ℕ → ℝ) {j : ℕ} (hj : j ≤ 20) :
    prefixAP N w j = ∑ i ∈ range j, ∑ r ∈ U20.band N i, ap N w r :=
  (sum_intervals N (primes N) (ap N w) hj).symm

theorem ap_by_parts (N : ℕ) (w : ℕ → ℝ) {j : ℕ} (hj : j ≤ 20) :
    (∑ i ∈ range j, (∑ r ∈ U20.band N i, ap N w r) *
      (penalties.getD i 0 : ℝ) / 10^7) =
      ∑ i ∈ range j, prefixAP N w (i+1) * delta j i := by
  simp_rw [mul_div_assoc]
  rw [summation_by_parts]
  refine sum_congr rfl fun i hi => ?_
  rw [prefixAP_eq N w ((mem_range.mp hi).trans_le hj)]
  rfl

theorem payment_eq_ap (N : ℕ) {j : ℕ} (hj : j ≤ 20) :
    (∑ i ∈ range j, ∑ q ∈ live N, charge N i (N-q)) =
      ∑ i ∈ range j, prefixAP N (U20.liveWeight N) (i+1) * delta j i := by
  simp_rw [U20.charge_ap]
  exact ap_by_parts N _ hj

def siftedWeight (N q : ℕ) : ℝ := indicator (small N ordinary) (N-q)

theorem payment_le_sifted_ap (N : ℕ) {j : ℕ} (hj : j ≤ 20) :
    (∑ i ∈ range j, ∑ q ∈ live N, charge N i (N-q)) ≤
      ∑ i ∈ range j, prefixAP N (siftedWeight N) (i+1) * delta j i := by
  rw [← ap_by_parts N _ hj]
  exact sum_le_sum fun i _ => U20.charge_le_sifted_ap N i

theorem prefixAP_live (N k : ℕ) :
    prefixAP N (U20.liveWeight N) k =
      ∑ r ∈ interval N (primes N) 0 k, ((U20.fiber N r).card : ℝ) := by
  simp only [prefixAP, U20.ap_card]

/-- Only prefixes with a positive coefficient need upper bounds. -/
theorem payment_le_of_prefix (N : ℕ) {j : ℕ} (hj : j ≤ 20) (B : ℕ → ℝ)
    (h : ∀ i < j, 0 < delta j i → prefixAP N (U20.liveWeight N) (i+1) ≤ B (i+1)) :
    (∑ i ∈ range j, ∑ q ∈ live N, charge N i (N-q)) ≤
      ∑ i ∈ range j, B (i+1) * delta j i := by
  rw [payment_eq_ap N hj]
  refine sum_le_sum fun i hi => ?_
  rcases (delta_nonneg (i := i) hj).eq_or_lt with he | hp
  · simp only [← he, mul_zero, le_refl]
  exact mul_le_mul_of_nonneg_right (h i (mem_range.mp hi) hp) hp.le

def markerPrefix (k : ℕ) : ℝ :=
  ∑ i ∈ range k, (markerPrices.getD i 0 : ℝ) / markerScale

/-- The same transformation on the reference prices preserves the budget of each prefix. -/
theorem prices_by_parts {j : ℕ} (hj : j ≤ 20) :
    (∑ i ∈ range j, a i) = ∑ i ∈ range j, markerPrefix (i+1) * delta j i := by
  unfold markerPrefix delta
  rw [← summation_by_parts (fun i => (markerPrices.getD i 0 : ℝ) / markerScale) tariff j]
  refine sum_congr rfl fun i hi => ?_
  have he : ∀ k : Fin 20, (penalties.zipWith (· * ·) markerPrices).getD k.val 0 =
      penalties.getD k.val 0 * markerPrices.getD k.val 0 := by decide +kernel
  rw [a, he ⟨i,(mem_range.mp hi).trans_le hj⟩, Nat.cast_mul, tariff, div_mul_div_comm,
    mul_comm (penalties.getD i 0 : ℝ)]

theorem payment_le_prices (N : ℕ) {j : ℕ} (hj : j ≤ 20)
    (h : ∀ i < j, 0 < delta j i →
      prefixAP N (U20.liveWeight N) (i+1) ≤ markerPrefix (i+1) * H N) :
    (∑ i ∈ range j, ∑ q ∈ live N, charge N i (N-q)) ≤ (∑ i ∈ range j, a i) * H N := by
  refine (payment_le_of_prefix N hj (fun k => markerPrefix k * H N) h).trans_eq ?_
  rw [prices_by_parts hj, sum_mul]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

/-- The active table has just three drops, at prefix lengths 1, 5 and 19. -/
theorem three_prefixes (F : ℕ → ℝ) :
    (∑ i ∈ range 19, F (i+1) * delta 19 i) =
      (F 1 * 5660377 + F 5 * 2264151 + F 19 * 7924528) / 10^7 := by
  have he : (∑ i ∈ ({0,4,18} : Finset ℕ), F (i+1) * delta 19 i) =
      ∑ i ∈ range 19, F (i+1) * delta 19 i := by
    refine sum_subset (by decide) fun i hi ho => ?_
    have h : ∀ k : Fin 19, k.val ∉ ({0,4,18} : Finset ℕ) →
        k.val + 1 < 19 ∧ penalties.getD k.val 0 = penalties.getD (k.val+1) 0 := by
      decide +kernel
    obtain ⟨hlt,hp⟩ := h ⟨i,mem_range.mp hi⟩ ho
    simp only [delta, tariff, ite_eq_left hlt, hp, sub_self, mul_zero]
  rw [← he]
  norm_num [delta, tariff, penalties, List.getD]
  ring

theorem payment_eq_counts (N : ℕ) {j : ℕ} (hj : j ≤ 20) :
    (∑ i ∈ range j, ∑ q ∈ live N, charge N i (N-q)) =
      ∑ i ∈ range j, (∑ q ∈ live N, ((U18.band N (N-q) 0 (i+1)).card : ℝ)) *
        delta j i := by
  rw [sum_comm]
  simp_rw [initial_charge_eq N _ hj, sum_mul]
  exact sum_comm

/-- The three terms retain the lower prices for factors above the first cuts. -/
theorem pay_eq_three (N m : ℕ) :
    pay (charge N) m =
      (((U18.band N m 0 1).card : ℝ) * 5660377 +
       ((U18.band N m 0 5).card : ℝ) * 2264151 +
       ((U18.band N m 0 19).card : ℝ) * 7924528) / 10^7 := by
  rw [pay, sum_range_succ, Joint.zero_charge, add_zero,
    initial_charge_eq N m (by decide : 19 ≤ 20)]
  exact three_prefixes fun k => ((U18.band N m 0 k).card : ℝ)

theorem payment_eq_three (N : ℕ) :
    (∑ i ∈ range 19, ∑ q ∈ live N, charge N i (N-q)) =
      (prefixAP N (U20.liveWeight N) 1 * 5660377 +
       prefixAP N (U20.liveWeight N) 5 * 2264151 +
       prefixAP N (U20.liveWeight N) 19 * 7924528) / 10^7 :=
  (payment_eq_ap N (by decide : 19 ≤ 20)).trans (three_prefixes _)

/-- Three cumulative estimates suffice for the original total allowance. -/
theorem payment_le_A (N : ℕ) (h : ∀ k ∈ ({1,5,19} : Finset ℕ),
    prefixAP N (U20.liveWeight N) k ≤ markerPrefix k * H N) :
    (∑ i ∈ range 19, ∑ q ∈ live N, charge N i (N-q)) ≤ A * H N := by
  have hz : a 19 = 0 := by
    have h₀ : (penalties.zipWith (· * ·) markerPrices).getD 19 0 = 0 := rfl
    rw [a, h₀, Nat.cast_zero, zero_div]
  have ha := a_sum
  rw [sum_range_succ, hz, add_zero, prices_by_parts (by decide : 19 ≤ 20),
    three_prefixes] at ha
  rw [payment_eq_three, ← ha]
  linarith only [h 1 (by decide), h 5 (by decide), h 19 (by decide)]

/-- Insert the cumulative sieve bound into the rank decomposition. -/
theorem loss_le_sifted {N : ℕ} (hn : threshold ≤ N) :
    loss N (W N) ≤ (∑ i ∈ Ico 3 11, reduced N (charge N) i) +
      (prefixAP N (siftedWeight N) 1 * 5660377 +
       prefixAP N (siftedWeight N) 5 * 2264151 +
       prefixAP N (siftedWeight N) 19 * 7924528) / 10^7 + H N / 10^100 := by
  have h := payment_le_sifted_ap N (by decide : 19 ≤ 20)
  rw [three_prefixes] at h
  simp_rw [U20.charge_ap] at h
  exact (Top.total_bound hn).trans (add_le_add (add_le_add le_rfl h) le_rfl)

end Article169.V19
