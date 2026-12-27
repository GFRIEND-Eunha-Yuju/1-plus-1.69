import MixedCount74
import R71A15
import QuarticEnvelope74

/-!
Use the marked fourth moment and retain the gain at multiplicity zero
or one. Cancel the same third moment in the row and rank bounds before
charging the remaining expenses. The expense estimates are hypotheses
of the counting implications only.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.MixedScale74
open Finset Filter Real Sift Charge55
variable {N : ℕ}

theorem ranks_with_low (hn : threshold ≤ N) (he : Even N) :
    0.6015243872328664122510435 * H N + 0.60414579401715 * (H N / log N) +
      3 * Base58.triples N - 25.7307399 * totalErr N + R71A15.lowSpill N -
      Rank70.debit N < ((Band59.short N).card : ℝ) := by
  unfold Rank70.debit
  linarith only [Rank70.short_raw hn he, R71A15.mixed_with_low hn,
    R71A12.mixed_lower hn he, QuarticEnvelope74.bound hn he, P13.hpos (above hn)]

theorem short_with_low (hn : threshold ≤ N) (he : Even N) :
    0.6240239589690364122510435 * H N + 0.62664536575309 * (H N / log N) -
      34.7307399 * totalErr N + R71A15.lowSpill N - Rank70.debit N < (D b170 N : ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index, b170])))
  linarith only [ranks_with_low hn he, R71A13.triples_with_log_finer hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- The positive low-multiplicity term occurs once, on the rank side. -/
theorem joint_with_low (hn : threshold ≤ N) (he : Even N) :
    218.89693081422227852470 * H N + 35.7946184 * R71A15.lowSpill N -
      expenses N - 1817.5663848701547 * totalErr N < 89.7946184 * (D b170 N : ℝ) := by
  have hs : ((Band59.short N).card : ℝ) ≤ (D b170 N : ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index, b170]))
  unfold expenses
  linarith only [rows hn he, ranks_with_low hn he, hs, P13.hpos (above hn)]

theorem gain_with_low (hn : threshold ≤ N) :
    218.87607584623957 * H N + 0.02054614112301937749 * H N <
      218.89662198736258937750 * H N + 35.7946184 * R71A15.lowSpill N := by
  linarith only [P13.hpos (above hn), R71A15.lowSpill_nonneg (N := N)]

theorem count_with_low (hn : threshold ≤ N) (he : Even N)
    (h : expenses N + 1817.5663848701547 * totalErr N ≤
      218.89662198736258937750 * H N + 35.7946184 * R71A15.lowSpill N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  linarith only [joint_with_low hn he, h, P13.hpos (above hn)]

theorem count_of_bill (hn : threshold ≤ N) (he : Even N)
    (h : Sharp54.bill N + 368.90420910000018 * totalErr N ≤
      65.04541566946872036345 * H N + Count74.correction N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  have hp := P13.hpos (above hn)
  have hq : H N / log N ≤ H N / 10^20 :=
    div_le_div_of_nonneg_left hp.le (by positivity) (by linarith only [K15.huge hn])
  unfold Sharp54.bill Count74.correction at h
  linarith only [raw hn he, Sharp54.account hn, hp, hq, h]

/-- Each alternative is sufficient for the pointwise count. -/
def Remaining (N : ℕ) : Prop :=
  expenses N + 1817.5663848701547 * totalErr N ≤
    218.89662198736258937750 * H N + 35.7946184 * R71A15.lowSpill N ∨
  Rank70.debit N + 34.7307399 * totalErr N ≤
    0.6240205197110364122510435 * H N + 0.62664536575309 * (H N / log N) +
      R71A15.lowSpill N ∨
  Sharp54.bill N + 368.90420910000018 * totalErr N ≤
    65.04541566946872036345 * H N + Count74.correction N

theorem count (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  rcases h with h | h | h
  · exact count_with_low hn he h
  · linarith only [short_with_low hn he, h]
  · exact count_of_bill hn he h

theorem printed_of_remaining
    (h : ∀ N : ℕ, Even N → threshold ≤ N → Remaining N) : Statement312 :=
  fun N he hn ↦ count hn he (h N he hn)

/-- No external distribution premise or explicit start for this estimate. -/
theorem eventual_joint : ∀ᶠ N : ℕ in atTop, Even N →
    218.89693081422227852469 * H N + 35.7946184 * R71A15.lowSpill N - expenses N <
      89.7946184 * (D b170 N : ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  linarith only [joint_with_low hn he, Band55.small_error hn hb, P13.hpos (above hn)]

end Article169.MixedScale74

