import Reduction74
import QuarticEnvelope74
import Triples74
import R74PairGrid

/-! Apply the 144-cell triple bound to the signed sieve, and the improved
fourth moment to the rank exclusions. The same cubic term occurs with
opposite signs, so the triple improvement is used only in the sieve alone. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Sieve74
open Finset Filter Sift Charge55
variable {N : ℕ}

theorem raw (hn : threshold ≤ N) (he : Even N) :
    65.04547739570788931 * H N + Count74.correction N -
      469.11068400000018 * totalErr N < Budget64.S N := by
  have h := Pool74.raw hn he
  unfold Pool74.slack at h
  unfold Budget64.S Count74.correction
  linarith only [h,Triples74.explicit_tight hn he,P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    65.0454773957078893 * H N < Budget64.S N := by
  linarith only [raw hn he,Count74.correction_nonneg hn,
    Band55.small_error hn hb,P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.627828993009596 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  have h := lower hn he hb
  unfold Budget64.S at h
  linarith only [h,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    65.0454773957078893 * H N < Budget64.S N ∧
    Joint.Pooled N 1.627828993009596 ∧
    Budget64.rowFee N ≤ 1.627828993009596 ∧ Joint.Pooled N 1.699998 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨lower hn he hb, pooled hn he hb, (Budget64.exact_rows hn _).mp (pooled hn he hb),
    Pool74.pooled_of_le hn he hb (by norm_num)⟩

theorem start : ∃ n₀ : ℕ, threshold ≤ n₀ ∧ ∀ N : ℕ, n₀ ≤ N → Even N →
    65.0454773957078893 * H N < Budget64.S N ∧
      Joint.Pooled N 1.627828993009596 ∧ Joint.Pooled N 1.699998 := by
  obtain ⟨k,h⟩ := eventually_atTop.1 eventual
  refine ⟨max threshold k,le_max_left _ _,fun N hn he ↦ ?_⟩
  obtain ⟨hs,hf,_,hp⟩ := h N ((le_max_right _ _).trans hn) he
  exact ⟨hs,hf,hp⟩

theorem ranks (hn : threshold ≤ N) (he : Even N) :
    0.601524387232865 * H N + 0.60414579401715 * (H N / Real.log N) +
      3 * Base58.triples N - 25.7307399 * totalErr N - Rank70.debit N <
      ((Band59.short N).card:ℝ) := by
  unfold Rank70.debit
  linarith only [Rank70.short_raw hn he, Spill70.mixed hn, R71A12.mixed_lower hn he,
    QuarticEnvelope74.bound hn he, P13.hpos (above hn)]

theorem rank_floor (hn : threshold ≤ N) (he : Even N) :
    0.624023958969035 * H N + 0.62664536575309 * (H N / Real.log N) -
      34.7307399 * totalErr N - Rank70.debit N < ((Band59.short N).card:ℝ) := by
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [ranks hn he, R71A13.triples_with_log_finer hn he, hq]

theorem rank_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.624023958969034 * H N - (R66A11.rankWeight N 3 + R66A11.rankWeight N 4) <
      (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  linarith only [rank_floor hn he,hp,hq,Band55.small_error hn hb,Rank70.debit_le hn]

theorem floor_count (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.618583939465748 * H N + 0.62664536575309 * (H N / Real.log N) -
      (34.7307399 + 41/566 + 589/2547) * totalErr N - Reduction74.cost N < (D b N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  linarith only [rank_floor hn he, Reduction74.price hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    3 * (65.04547545797390154 * H N + Count74.correction N -
      469.11068400000018 * totalErr N - Sharp54.bill N) +
    35.7946184 * (0.658360994414978 * H N + 0.60414579401715 * (H N / Real.log N) -
      (16.7307399 + 41/566 + 589/2547) * totalErr N - Reduction74.cost N) <
    89.7946184 * (D b170 N:ℝ) := by
  have h := Count74.rows hn he
  unfold Pool74.slack at h
  have hs : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  linarith only [h,ranks hn he,hs,Reduction74.price hn he]

/-- These are residual estimates on explicitly defined sums, not hypotheses
on the number of successful representations. Any one suffices at each N. -/
def Needed (N : ℕ) : Prop :=
  Reduction74.cost N + (34.7307399 + 41/566 + 589/2547) * totalErr N ≤
    0.618580500207748 * H N + 0.62664536575309 * (H N / Real.log N) ∨
  Sharp54.bill N + 469.11068400000018 * totalErr N ≤
    65.04541548906388930 * H N + Count74.correction N ∨
  Sharp54.bill N + 469.11068400000018 * totalErr N ≤
    65.04541559034849001138 * H N + R74PairGrid.bonus N ∨
  3 * (Sharp54.bill N + 469.11068400000018 * totalErr N - Count74.correction N) +
    35.7946184 * (Reduction74.cost N + (16.7307399 + 41/566 + 589/2547) * totalErr N -
      0.60414579401715 * (H N / Real.log N)) ≤
    (3 * 65.04541355132990154 + 35.7946184 * 0.658357555156978) * H N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Needed N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h | h | h | h
  · linarith only [h, floor_count hn he (by norm_num [Band59.index,b170] : Band59.index ≤ b170)]
  · have h1 := raw hn he
    unfold Budget64.S at h1
    unfold Sharp54.bill at h
    linarith only [Sharp54.account hn,h1,h,P13.hpos (above hn)]
  · exact R74PairGrid.count_of_bill hn he h
  · linarith only [joint hn he,h]

theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N → Needed N) : Statement312 :=
  fun N he hn ↦ point hn he (h N he hn)

theorem eventual_floor : ∀ᶠ N : ℕ in atTop, Even N →
    0.618583939465747 * H N - Reduction74.cost N < (D b170 N:ℝ) ∧
    65.04547749699249001137 * H N - Sharp54.bill N < 18 * (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have ha := floor_count hn he (by norm_num [Band59.index,b170] : Band59.index ≤ b170)
  have h := R74PairGrid.lower hn he hb
  unfold Budget64.S at h
  unfold Sharp54.bill
  exact ⟨by linarith only [ha,hp,hq,Band55.small_error hn hb],
    by linarith only [h, Sharp54.account hn, hp]⟩

theorem eventual_count (h : ∀ᶠ N : ℕ in atTop, Even N →
    Reduction74.cost N ≤ 0.618580500207747 * H N ∨
    Sharp54.bill N ≤ 65.04541559034849001137 * H N) :
    ∀ᶠ N : ℕ in atTop, Even N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  filter_upwards [eventual_floor,h] with N hs hc he
  rcases hc he with h1|h2
  · linarith only [(hs he).1,h1]
  · linarith only [(hs he).2,h2]

/-- A counterexample to the printed density would have to violate the
combined inequality as well as each of the two separate bounds. -/
theorem obstruction : ∀ᶠ N : ℕ in atTop, Even N →
    (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N →
    0.618580500207747 * H N < Reduction74.cost N ∧
    65.04541559034849001137 * H N < Sharp54.bill N ∧
    (3 * 65.04541355132990 + 35.7946184 * 0.658357555156977) * H N <
      3 * Sharp54.bill N + 35.7946184 * Reduction74.cost N := by
  filter_upwards [eventual_floor, Prefix54.eventual, eventually_ge_atTop threshold]
    with N hf hb hn he hd
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  refine ⟨by linarith only [(hf he).1,hd],by linarith only [(hf he).2,hd],?_⟩
  linarith only [joint hn he,hp,hq,hd,Count74.correction_nonneg hn,Band55.small_error hn hb]

end Article169.Sieve74
