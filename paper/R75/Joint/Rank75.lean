import Incidence75
import Next75A14
import Next75A13
import Next75A04
import Side75A01
import Side75A20

/-! Combine the marked moments with the improved small strip. The signed
high-rank bound uses only the spill outside single anchors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Rank75
open Finset Filter Sift Charge55
variable {N : ℕ}

theorem priced (hn : threshold ≤ N) (he : Even N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + Panel74.surplus N +
      Panel74.unused N ≤ Reduction74.cost N +
      0.000244380801652 * H N + (41/566) * totalErr N := by
  have h := Panel74.common hn
  rw [← sum_filter_add_sum_filter_not (R70A01.panel N)
    (fun x => V04.size N x.2 < 0.1165)] at h
  unfold Reduction74.cost Panel74.tail
  linarith only [h,Next75A04.strip hn he]

def credit (N : ℕ) :=
  Panel74.surplus N + (589/1698) * Side75A15.unusedHits N +
    0.13074 * ((Side75A15.collisions N).card:ℝ)

theorem nonneg (N : ℕ) : 0 ≤ credit N := by
  have hs : 0 ≤ Panel74.surplus N := sum_nonneg fun _ hp ↦ (R70A04.surplus_pos hp).le
  have hu : 0 ≤ Side75A15.unusedHits N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  unfold credit
  positivity

theorem before (hn : threshold ≤ N) (he : Even N) :
    0.6059433661382107 * H N + 0.605954250457760 * (H N / Real.log N) +
      3 * Base58.triples N - (32426499581/1195675000) * totalErr N -
      Reduction74.cost N + credit N < ((Band59.short N).card:ℝ) := by
  have hd := Side75A15.collision_refund hn
  have ha := Next75A14.short_raw hn he
  unfold Finish67.charge at ha
  unfold credit
  linarith only [ha,Incidence75.aggregate hn,R71A12.mixed_lower hn he,
    Moment75.mixed_lower hn he,Next75A13.mixed_lower hn he,Next75A02.lower004 hn he,
    QuarticEnvelope74.bound hn he,hd,priced hn he,P13.hpos (above hn)]

theorem floor_count (hn : threshold ≤ N) (he : Even N) :
    0.6284429378743807 * H N + 0.628453822193705 * (H N / Real.log N) -
      (32426499581/1195675000 + 9) * totalErr N - Reduction74.cost N + credit N <
      (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [before hn he,R71A13.triples_with_log_finer hn he,hq]

theorem rank_bound (hn : threshold ≤ N) (he : Even N) :
    0.6258324242046001 * H N + 0.628453822193705 * (H N / Real.log N) -
      (49144/1415) * totalErr N - Rank70.debit N < (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold Rank70.debit
  linarith only [Next75A14.short_raw hn he,Side75A16.mixed hn,R71A12.mixed_lower hn he,
    QuarticEnvelope74.bound hn he,R71A13.triples_with_log_finer hn he,hp,hq]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.605954250458366 * H N + 0.605954250457760 * (H N / Real.log N) -
      9 * totalErr N + Side75A20.rebate N - Side75A20.signedCost N < (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  have hd := Side75A20.debit_signed hn
  unfold Rank70.debit at hd
  unfold Side75A20.rebate
  linarith only [hd,Next75A14.short_raw hn he]

#print axioms before
#print axioms floor_count
#print axioms rank_bound
#print axioms signed
end Article169.Rank75
