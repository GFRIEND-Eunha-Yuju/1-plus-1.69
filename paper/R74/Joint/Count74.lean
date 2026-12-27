import Pool74
import Rank70
import R71A12
import R71A13
import R71A14

/-! A common third moment in the two bounds for D. The debit and the
angular and exclusion bill remain real functions of N in all unconditional
conclusions. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.Count74
open Finset Filter Sift Charge55
variable {N : ℕ}

def correction (N : ℕ) : ℝ :=
  234.6753261502576093904840845060330576554 * (H N / Real.log N) +
  5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N

theorem correction_nonneg (hn : threshold ≤ N) : 0 ≤ correction N := by
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hr : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  unfold correction
  linarith only [hm, hr, hq]

/-- The row lower bound, counted after the full angular and exclusion bill. -/
theorem rows (hn : threshold ≤ N) (he : Even N) :
    65.04547545797390154 * H N + correction N + 35.7946184 * Pool74.slack N -
      469.11068400000018 * totalErr N - Sharp54.bill N < 18 * (D b170 N:ℝ) := by
  unfold correction Sharp54.bill
  linarith only [Pool74.raw hn he, Sharp54.account hn, P13.hpos (above hn)]

theorem ranks (hn : threshold ≤ N) (he : Even N) :
    0.600950386390242 * H N + 0.60414579401715 * (H N / Real.log N) +
      3 * Base58.triples N - 25.7307399 * totalErr N - Rank70.debit N <
      ((Band59.short N).card:ℝ) := by
  unfold Rank70.debit
  linarith only [Rank70.short_raw hn he, Spill70.mixed hn, R71A12.mixed_lower hn he,
    R71A14.bound_refined hn he, P13.hpos (above hn)]

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.623449958126412 * H N + 0.62664536575309 * (H N / Real.log N) -
      34.7307399 * totalErr N - Rank70.debit N < ((Band59.short N).card:ℝ) := by
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [ranks hn he, R71A13.triples_with_log_finer hn he, hq]

theorem rank_count (hn : threshold ≤ N) (he : Even N) :
    0.663227013075642 * H N + 0.60414579401715 * (H N / Real.log N) -
      3 * Pool74.slack N - 16.7307399 * totalErr N - Rank70.debit N < (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  unfold Pool74.slack
  linarith only [ranks hn he]

/-- Cancel the shared triple term before estimating its size. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    3 * (65.04547545797390154 * H N + correction N -
      469.11068400000018 * totalErr N - Sharp54.bill N) +
    35.7946184 * (0.663227013075642 * H N + 0.60414579401715 * (H N / Real.log N) -
      16.7307399 * totalErr N - Rank70.debit N) <
    89.7946184 * (D b170 N:ℝ) := by
  linarith only [rows hn he, rank_count hn he]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Budget64.rowFee N ≤ 1.627829100662 ∧
    65.04547545797390 * H N - Sharp54.bill N < 18 * (D b170 N:ℝ) ∧
    0.623449958126411 * H N - Rank70.debit N < (D b170 N:ℝ) ∧
    3 * (65.04547545797390 * H N - Sharp54.bill N) +
      35.7946184 * (0.663227013075641 * H N - Rank70.debit N) <
      89.7946184 * (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have herr := Band55.small_error hn hb
  refine ⟨(Budget64.exact_rows hn _).mp (Pool74.pooled_of_le hn he hb le_rfl), ?_, ?_, ?_⟩
  · linarith only [rows hn he, hp, correction_nonneg hn, Pool74.slack_nonneg hn he, herr]
  · refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
      (by norm_num [Band59.index,b170])))
    linarith only [short hn he, hp, hq, herr]
  · linarith only [joint hn he, hp, hq, correction_nonneg hn, herr]

/-- Sufficient bounds for the remaining losses, with the distribution error
explicit for every N above the printed threshold. -/
def Budget (N : ℕ) : Prop :=
  Sharp54.bill N + 469.11068400000018 * totalErr N ≤
    65.04541355132990154 * H N + correction N + 35.7946184 * Pool74.slack N ∨
  Rank70.debit N + 34.7307399 * totalErr N ≤
    0.623446518868412 * H N + 0.62664536575309 * (H N / Real.log N) ∨
  3 * (Sharp54.bill N + 469.11068400000018 * totalErr N - correction N) +
    35.7946184 * (Rank70.debit N + 16.7307399 * totalErr N -
      0.60414579401715 * (H N / Real.log N)) ≤
    (3 * 65.04541355132990154 + 35.7946184 * 0.663223573817642) * H N

theorem count (hn : threshold ≤ N) (he : Even N) (h : Budget N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h | h | h
  · linarith only [rows hn he,h]
  · refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
      (by norm_num [Band59.index,b170])))
    linarith only [short hn he,h]
  · linarith only [joint hn he,h]

theorem statement (h : ∀ N : ℕ, Even N → threshold ≤ N → Budget N) : Statement312 :=
  fun N he hn ↦ count hn he (h N he hn)

theorem integer (h : ∀ N : ℕ, Even N → threshold ≤ N → Budget N)
    (n : ℕ) (he : Even n) (hn : E 7 14000 ≤ n) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      n = p + r*q ∧ r^500000 ≤ q^349999 :=
  integer_conclusion (statement h) n he hn

end Article169.Count74
