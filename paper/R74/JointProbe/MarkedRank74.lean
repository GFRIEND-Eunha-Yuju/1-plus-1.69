import RankBalance74
import Rank70
import R71A12
import R71A13

/-!
Use the sharper marked fourth moment and low-multiplicity term in the rank-three and rank-four
count. The outside contribution remains inside Rank70.debit throughout.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
namespace Article169.MarkedRank74
open Finset Filter Sift Charge55
variable {N : ℕ}

def saved (N : ℕ) : ℝ :=
  R71A15.lowSpill N + 4 * (0.0018127252336441469372391 * H N + 3.9 * totalErr N - Quartic70.fourth N) +
  0.3769133 * (Base60.missed N - (0.01228265 * H N - 3 * totalErr N))

theorem saved_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ saved N := by
  unfold saved
  linarith only [R71A15.lowSpill_nonneg (N := N), QuarticEnvelope74.bound hn he, R71A12.mixed_lower hn he]

theorem ranks (hn : threshold ≤ N) (he : Even N) :
    0.6015243872328663122510436 * H N + 0.60414579401715 * (H N / Real.log N) +
      3 * Base58.triples N + saved N - 25.7307399 * totalErr N - Rank70.debit N <
      ((Band59.short N).card : ℝ) := by
  unfold Rank70.debit saved
  linarith only [Rank70.short_raw hn he, R71A15.mixed_with_low hn, P13.hpos (above hn)]

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.6240239589690363122510436 * H N + 0.6266453657530950042826383 * (H N / Real.log N) +
      saved N - 34.7307399 * totalErr N - Rank70.debit N <
      ((Band59.short N).card : ℝ) := by
  linarith only [ranks hn he, R71A13.triples_with_log_finer hn he]

theorem lower (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.6240239589690363122510436 * H N + 0.6266453657530950042826383 * (H N / Real.log N) +
      saved N - 34.7307399 * totalErr N - Rank70.debit N < (D b N : ℝ) :=
  lt_of_lt_of_le (short hn he) (Nat.cast_le.mpr (Band59.lower_count hn hb))

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.6240239589690363122510435 * H N - Rank70.debit N < (D b170 N : ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have h := lower hn he (by norm_num [Band59.index,b170] : Band59.index ≤ b170)
  linarith only [h, hp, saved_nonneg hn he, Band55.small_error hn hb,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

/-- A sufficient condition for the count, with all losses displayed. -/
theorem count_of_debit (hn : threshold ≤ N) (he : Even N)
    (hd : Rank70.debit N + 34.7307399 * totalErr N ≤
      0.6240205197110363122510436 * H N + 0.6266453657530950042826383 * (H N / Real.log N) + saved N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  have h := lower hn he (by norm_num [Band59.index,b170] : Band59.index ≤ b170)
  linarith only [h,hd]

/-- Use the exact normalization of RankBalance74.cost for a direct comparison. -/
theorem same_cost (hn : threshold ≤ N) (he : Even N) :
    0.6240239589690363122510436 * H N +
      0.6266453657530950042826383 * (H N / Real.log N) - RankBalance74.cost N <
        (D b170 N : ℝ) := by
  have h := lower hn he (by norm_num [Band59.index,b170] : Band59.index ≤ b170)
  unfold saved at h
  unfold RankBalance74.cost RankBalance74.ranks
  linarith only [h, Rank70.debit_le hn, QuarticEnvelope74.bound hn he, R71A12.mixed_lower hn he]

theorem gain :
    (0.6240239589690363122510436 : ℝ) - 0.6239976472622834122510435 =
      0.0000263117067529000000001 := by norm_num

theorem count_of_cost (hn : threshold ≤ N) (he : Even N)
    (hc : RankBalance74.cost N ≤ 0.6240205197110363122510436 * H N +
      0.6266453657530950042826383 * (H N / Real.log N)) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  linarith only [hc,same_cost hn he]

end Article169.MarkedRank74
