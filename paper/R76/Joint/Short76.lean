import Union76
import A76N04
import A76N16

/-! Apply the improved partner estimate once, then collect singleton
and collision contributions. Reuse the result before passing to D. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Short76
open Finset Sift Base57 BQ16 Anchor57 Charge55
variable {N p : ℕ}

open Filter
def cost (N : ℕ) : ℝ := Count75.cost N - 0.10597 * Next75A15.singlePairs N

theorem before (hn : threshold ≤ N) (he : Even N) :
    0.6061937487627724 * H N + 0.6060337376320579 * (H N / Real.log N) +
      3 * Base58.triples N - (429972418829/14348100000) * totalErr N -
      cost N < ((Band59.short N).card:ℝ) := by
  have ha := A76N04.short_raw hn he
  unfold Finish67.charge at ha
  unfold cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [ha,A76N16.aggregate hn,R71A12.mixed_lower hn he,Moment75.mixed_lower hn he,
    Next75A13.mixed_lower hn he,Next75A02.lower004 hn he,Next75A19.mixed_lower_log hn he,
    QuarticEnvelope74.bound hn he,Rank75.priced hn he,P13.hpos (above hn),hq]

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.6286933204989424 * H N + 0.6285333093680028 * (H N / Real.log N) -
      (429972418829/14348100000 + 9) * totalErr N -
      cost N < ((Band59.short N).card:ℝ) := by
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [before hn he,R71A13.triples_with_log_finer hn he,hq]

theorem count (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.6286933204989424 * H N + 0.6285333093680028 * (H N / Real.log N) -
      (429972418829/14348100000 + 9) * totalErr N - cost N < (D b N:ℝ) :=
  (short hn he).trans_le (Nat.cast_le.mpr (Band59.lower_count hn hb))

theorem mixed (hn : threshold ≤ N) (he : Even N) :
    3.20149942048409473 * H N + 2.509 * (H N / Real.log N) + R70A12.markedErr N -
      94.64 * totalErr N - cost N - Clip76.burden N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have he0 : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [Clip76.alone hn,Clip76.lower hn he,short hn he,he0,
    div_nonneg hp.le (Real.log_natCast_nonneg N),hp]

def combined (N : ℕ) := cost N + Clip76.burden N + (80/89) * (A76N18.long N).card

theorem both (hn : threshold ≤ N) (he : Even N) :
    4.9683681557649925 * H N + 2.509 * (H N / Real.log N) + R70A12.markedErr N -
      114.06 * totalErr N - combined N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have he0 : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold combined
  linarith only [Clip76.combine hn,Clip76.lower hn he,short hn he,he0,
    div_nonneg hp.le (Real.log_natCast_nonneg N),hp,A76N18.short_lower hn he]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.6286933204989423 * H N - cost N < ((Band59.short N).card:ℝ) ∧
    3.2014994204840947 * H N - cost N - Clip76.burden N < (D b170 N:ℝ) ∧
    4.9683681557649924 * H N - combined N < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs := Band55.small_error hn hb
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  exact ⟨by linarith only [hp,hq,hs,short hn he],by linarith only [hp,hq,hs,hm,mixed hn he],
    by linarith only [hp,hq,hs,hm,both hn he]⟩

#print axioms eventual
end Article169.Short76
