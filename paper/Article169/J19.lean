import Article169.Five
import Article169.Z19

/-! A common nonnegative test for all marked progressions. Each live term
pays at most its positive weight, even if several marked factors occur. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
open scoped Classical
namespace Article169.J19
open Tables Angle Pricing Finset V19 Z19

private theorem pay_nonneg (N m : ℕ) : 0 ≤ pay (charge N) m :=
  sum_nonneg fun i _ => charge_nonneg N i m

/-- The fraction paid is independent of the marked prime. It is zero at zero tariff. -/
def U (N q : ℕ) : ℝ :=
  if q ∈ active N then min 1 (V17.positive N (N-q) / pay (charge N) (N-q)) else 0

theorem U_nonneg (N q : ℕ) : 0 ≤ U N q := by
  unfold U
  split
  · exact le_min zero_le_one (div_nonneg (le_max_right _ _) (pay_nonneg _ _))
  · exact le_rfl

theorem U_le_active (N q : ℕ) : U N q ≤ activeWeight N q := by
  unfold U activeWeight
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem U_le_one (N q : ℕ) : U N q ≤ 1 := by
  refine (U_le_active N q).trans ?_
  unfold activeWeight
  split <;> norm_num

theorem U_of_live {N q : ℕ} (hq : q ∈ live N) :
    U N q = min 1 (V17.positive N (N-q) / pay (charge N) (N-q)) := by
  by_cases hw : 0 < W N (N-q)
  · exact ite_eq_left (mem_active.mpr ⟨hq,hw⟩)
  simp [U, mem_active, hw, V17.positive, max_eq_right (le_of_not_gt hw)]

theorem U_of_pay_zero {N q : ℕ} (h : pay (charge N) (N-q) = 0) : U N q = 0 := by
  simp [U, h]

theorem U_pos_iff (N q : ℕ) :
    0 < U N q ↔ q ∈ active N ∧ 0 < pay (charge N) (N-q) := by
  constructor
  · intro hu
    constructor
    · by_contra hq
      simp [U, hq] at hu
    · exact (pay_nonneg _ _).lt_of_ne fun h => hu.ne (U_of_pay_zero h.symm).symm
  · rintro ⟨hq,hp⟩
    rw [U, ite_eq_left hq]
    exact lt_min zero_lt_one (div_pos ((mem_active.mp hq).2.trans_le (le_max_left _ _)) hp)

/-- The same fraction scales the sum of all the fees, including repeated band labels. -/
theorem pay_mul_U {N q : ℕ} (hq : q ∈ live N) :
    pay (charge N) (N-q) * U N q =
      min (V17.positive N (N-q)) (pay (charge N) (N-q)) := by
  rw [U_of_live hq]
  rcases (pay_nonneg N (N-q)).eq_or_lt with h | h
  · rw [← h, zero_mul, V17.positive, min_eq_right (le_max_right _ _)]
  rw [mul_min_of_nonneg _ _ h.le, mul_one, mul_div_cancel₀ _ h.ne', min_comm]

theorem residual_add_payment {N q : ℕ} (hq : q ∈ live N) :
    U20.residual N (N-q) + pay (charge N) (N-q) * U N q = V17.positive N (N-q) := by
  rw [pay_mul_U hq, V17.residual_add_min]

/-- Each marked progression lies between zero and the deletion bound. -/
theorem ap_bounds (N d : ℕ) :
    0 ≤ Sift.ap N (U N) d ∧ Sift.ap N (U N) d ≤ Sift.ap N (activeWeight N) d := by
  unfold Sift.ap
  constructor
  · refine sum_nonneg fun q _ => ?_
    split
    · exact U_nonneg _ _
    · exact le_rfl
  · refine sum_le_sum fun q _ => ?_
    split
    · exact U_le_active _ _
    · exact le_rfl

theorem prefix_bounds (N k : ℕ) :
    0 ≤ prefixAP N (U N) k ∧ prefixAP N (U N) k ≤ prefixAP N (activeWeight N) k :=
  ⟨sum_nonneg fun d _ => (ap_bounds N d).1, sum_le_sum fun d _ => (ap_bounds N d).2⟩

theorem bill_eq_min (N : ℕ) :
    bill N (U N) = ∑ q ∈ live N, min (V17.positive N (N-q)) (pay (charge N) (N-q)) := by
  have hz (q : ℕ) (hq : q ∉ live N) : U N q = 0 :=
    ite_eq_right (fun ha => hq (active_subset N ha))
  rw [bill_eq (Subset.refl (live N)) hz]
  exact sum_congr rfl fun _ hq => pay_mul_U hq

/-- The entire saving is absorbed into the weight, once per live term. -/
theorem fees_sub_bill (N : ℕ) : Five.fees N - bill N (U N) = V17.saving N := by
  change bill N (U20.liveWeight N) - _ = _
  rw [bill_eq (w := U20.liveWeight N) (Subset.refl (live N)) (fun q hq => ite_eq_right hq),
    bill_eq_min, ← sum_sub_distrib, V17.saving]
  refine sum_congr rfl fun q hq => ?_
  rw [U20.liveWeight, ite_eq_left hq, mul_one]
  rcases le_total (V17.positive N (N-q)) (pay (charge N) (N-q)) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_self]

/-- Five residual ranks and three cumulative progressions with a single test function. -/
theorem total_eq_three (N : ℕ) :
    Five.total N = (∑ i ∈ Ico 3 8, reduced N (charge N) i) +
      (prefixAP N (U N) 1 * 5660377 + prefixAP N (U N) 5 * 2264151 +
        prefixAP N (U N) 19 * 7924528) / 10^7 := by
  rw [Five.total, ← fees_sub_bill, add_sub_assoc, sub_sub_cancel]
  rfl

/-- Exact cumulative reference prices for the three marks. -/
theorem marker_values :
    markerPrefix 1 = 45558926865371 / 10^14 ∧
    markerPrefix 5 = 56474261377566 / 10^14 ∧
    markerPrefix 19 = 95854995822940 / 10^14 := by
  norm_num [markerPrefix, markerPrices, markerScale, sum_range_succ, List.getD]

theorem marker_total :
    (markerPrefix 1 * 5660377 + markerPrefix 5 * 2264151 +
      markerPrefix 19 * 7924528) / 10^7 = A := by
  have hz : a 19 = 0 := by
    have h : (penalties.zipWith (· * ·) markerPrices).getD 19 0 = 0 := rfl
    rw [a, h, Nat.cast_zero, zero_div]
  have ht := a_sum
  rw [sum_range_succ, hz, add_zero, prices_by_parts (by decide : 19 ≤ 20),
    three_prefixes] at ht
  exact ht

/-- A common additive error is multiplied only by the first tariff. -/
theorem bill_le {N : ℕ} {w : ℕ → ℝ} {e : ℝ}
    (h : ∀ k ∈ ({1,5,19} : Finset ℕ), prefixAP N w k ≤ (markerPrefix k + e) * H N) :
    bill N w ≤ (A + 15849056 / 10^7 * e) * H N := by
  rw [bill, ← marker_total]
  linarith only [h 1 (by decide), h 5 (by decide), h 19 (by decide)]

theorem total_le_A (N : ℕ) (h : ∀ k ∈ ({1,5,19} : Finset ℕ),
    prefixAP N (U N) k ≤ markerPrefix k * H N) :
    Five.total N ≤ (∑ i ∈ Ico 3 8, reduced N (charge N) i) + A * H N := by
  have hb := bill_le (N := N) (w := U N) (e := 0) (by simpa only [add_zero] using h)
  rw [mul_zero, add_zero] at hb
  rw [total_eq_three]
  exact add_le_add le_rfl hb

/-- The same numerical bound follows from the larger indicator on the active set. -/
theorem total_le_A_of_active (N : ℕ) (h : ∀ k ∈ ({1,5,19} : Finset ℕ),
    prefixAP N (activeWeight N) k ≤ markerPrefix k * H N) :
    Five.total N ≤ (∑ i ∈ Ico 3 8, reduced N (charge N) i) + A * H N :=
  total_le_A N fun k hk => (prefix_bounds N k).2.trans (h k hk)

end Article169.J19
