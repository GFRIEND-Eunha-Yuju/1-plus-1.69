import MixedPool74
import Coupled69

/-!
Preserve the coefficient of the unpriced third moment in R70A06.sieve.
Only the remaining 19.3556892 of the first-band price enters the maximum
over the disjoint loss classes. The old row reserve is never added to
the new one. The joint bound uses the same cost as R70A06.balance.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.MixedScale74
open Finset Real Sift Charge55 Base59 Finish67
open private Article169.MixedScale74.prices from MixedScale74
variable {N : ℕ}

theorem sieve (hn : threshold ≤ N) (he : Even N) :
    65.38673035840868921758 * H N + 232.26573920932482 * (H N / log N) +
      5.3207547 * Third58.refund N - 319.58742150000018 * totalErr N -
      16.4389292 * Base58.triples N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  have ht := Article169.MixedScale74.prices hn he (b := 19.3556892) (c := 19.3556892)
    (by norm_num) le_rfl (by norm_num)
  have ha := all_scaled hn he
  have hp := P13.hpos (above hn)
  have hq : H N / log N ≤ H N / 10^20 :=
    div_le_div_of_nonneg_left hp.le (by positivity) (by linarith only [K15.huge hn])
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold mass at ht ha
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Tail74.moments hn, Pool74.reserve_lower hn he,
    R71A08.anchor_full_tight hn he, R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R70A12.root_complement hn he, R70A12.singles_marked hn he,
    R71A08.base_tight hn he, ht, ha, hp, hq, hm]

/-- Exact gain over the H and error terms of R70A06.sieve. -/
theorem sieve_gain (N : ℕ) :
    (65.38673035840868921758 * H N - 319.58742150000018 * totalErr N) -
    (63.89133247382543 * H N - 398.3686379201258 * totalErr N) =
    1.49539788458325921758 * H N + 78.78121642012562 * totalErr N := by
  ring

/-- Use R71A10 without changing its statement or the third-moment multiplier. -/
theorem with_explicit_sharp (hn : threshold ≤ N) (he : Even N) :
    65.04547667277664879302 * H N + 232.26573920932482 * (H N / log N) +
      5.3207547 * Third58.refund N - 368.90420910000018 * totalErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [sieve hn he, R71A10.explicit_sharp hn he]

/-- Charging the full first-band weight on the common scale improves this further. -/
theorem direct (hn : threshold ≤ N) (he : Even N) :
    65.04547757611272036348 * H N + 232.26573920932482 * (H N / log N) +
      5.3207547 * Third58.refund N - 368.90420910000018 * totalErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  have hp := P13.hpos (above hn)
  have hq : H N / log N ≤ H N / 10^20 :=
    div_le_div_of_nonneg_left hp.le (by positivity) (by linarith only [K15.huge hn])
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [raw hn he, hq, hp, hm]

theorem coupled (hn : threshold ≤ N) (he : Even N) :
    0.6 * (65.38673035840868921758 * H N + 232.26573920932482 * (H N / log N) +
      5.3207547 * Third58.refund N) + 16.4389292 * (0.604024235911909 * H N - charge N) -
      3397.343646900000108 * totalErr N <
    0.6 * Budget64.S N + 16.4389292 * ((Band59.short N).card : ℝ) := by
  unfold Budget64.S
  linarith only [Coupled69.short_raw hn he, sieve hn he]

theorem balance (hn : threshold ≤ N) (he : Even N) :
    (3439258 : ℝ)/10^12 * H N +
      (49.16145618256920553054 * H N + 0.044993710394892 * (H N / log N) +
        47.408348699999892 * totalErr N - Coupled69.cost N) / 27.2389292 <
      (D b170 N : ℝ) := by
  have h := Ledger65.balance hn false
  rw [Ledger65.invariant] at h
  have hl : ((Band59.short N).card : ℝ) ≤ (D b170 N : ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  unfold Coupled69.cost Peak66.pending
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by norm_num : (0:ℝ) < 27.2389292)]
  linarith only [h, hl, coupled hn he, mul_lt_mul_of_pos_right margin.2 (P13.hpos (above hn)),
    P13.hpos (above hn)]

theorem count_of_cost (hn : threshold ≤ N) (he : Even N)
    (hc : Coupled69.cost N ≤ 49.16145618256920553054 * H N +
      0.044993710394892 * (H N / log N) + 47.408348699999892 * totalErr N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  exact lt_of_le_of_lt (le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr hc) (by norm_num : (0 : ℝ) ≤ 27.2389292))) (balance hn he)

end Article169.MixedScale74

