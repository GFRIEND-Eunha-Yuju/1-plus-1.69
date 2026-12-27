import Refund74

/-! Absolute lower bounds with explicit losses. The last two implications
state exactly which estimates would suffice for the printed theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Reduction74
open Finset Sift Filter Charge55
variable {N : ℕ}

/-- A much coarser distribution estimate suffices for this row fee alone. -/
theorem pooled_of_error (hn : threshold ≤ N) (he : Even N)
    (h : totalErr N ≤ 0.002769 * H N) : Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  have hc := Count74.correction_nonneg hn
  unfold Count74.correction at hc
  linarith only [Pool74.raw hn he, Pool74.slack_nonneg hn he,
    P13.hpos (above hn), hc, h]

def cost (N : ℕ) : ℝ := R66A12.bill N (R70A04.price N) + Panel74.tail N

theorem price (hn : threshold ≤ N) (he : Even N) :
    Rank70.debit N ≤ cost N + 0.005440019503287 * H N +
      (41/566 + 589/2547) * totalErr N := by
  have hs : 0 ≤ Panel74.surplus N := sum_nonneg fun _ hp ↦ (R70A04.surplus_pos hp).le
  unfold cost
  linarith only [Rank70.debit_le hn, Panel74.priced hn he, Refund74.analytic hn he, hs]

theorem lower (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.618009938623125 * H N + 0.62664536575309 * (H N / Real.log N) -
      (34.7307399 + 41/566 + 589/2547) * totalErr N - cost N < (D b N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  linarith only [Count74.short hn he, price hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    3 * (65.04547545797390154 * H N + Count74.correction N -
      469.11068400000018 * totalErr N - Sharp54.bill N) +
    35.7946184 * (0.657786993572355 * H N + 0.60414579401715 * (H N / Real.log N) -
      (16.7307399 + 41/566 + 589/2547) * totalErr N - cost N) <
    89.7946184 * (D b170 N:ℝ) := by
  linarith only [Count74.joint hn he,price hn he]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.618009938623124 * H N - cost N < (D b170 N:ℝ) ∧
    3 * (65.04547545797390 * H N - Sharp54.bill N) +
      35.7946184 * (0.657786993572354 * H N - cost N) < 89.7946184 * (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have herr := Band55.small_error hn hb
  have h := lower hn he (by norm_num [Band59.index,b170] : Band59.index ≤ b170)
  exact ⟨by linarith only [h,hp,hq,herr],
    by linarith only [joint hn he,hp,hq,herr,Count74.correction_nonneg hn]⟩

def Remaining (N : ℕ) : Prop :=
  cost N + (34.7307399 + 41/566 + 589/2547) * totalErr N ≤
    0.618006499365125 * H N + 0.62664536575309 * (H N / Real.log N)

/-- The estimate here is an input, including at the first integer of the tower. -/
theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N → Remaining N) : Statement312 := by
  intro N he hn
  have hh := h N he hn
  unfold Remaining at hh
  linarith only [lower hn he (by norm_num [Band59.index,b170] : Band59.index ≤ b170),hh]

/-- No explicit threshold is asserted for the eventual estimate. -/
theorem count_of_cost
    (h : ∀ᶠ N : ℕ in atTop, Even N → cost N ≤ 0.618006499365124 * H N) :
    ∀ᶠ N : ℕ in atTop, Even N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  filter_upwards [eventual,h] with N hs hc he
  linarith only [(hs he).1,hc he]

end Article169.Reduction74
