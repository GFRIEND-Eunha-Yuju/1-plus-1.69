import Shared76
import B76N13

/-! A common triple count occurs with opposite signs in the two lower
bounds. The net coefficient is positive. Only then apply its lower bound. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Fusion76
open Finset Sift Base57 BQ16 Anchor57 Charge55
variable {N p : ℕ}

open Filter

theorem before (hn : threshold ≤ N) (he : Even N) :
    0.60626393903502910 * H N + 0.6137592207705744 * (H N / Real.log N) +
      3 * Base58.triples N - (3592432402273/119878800000) * totalErr N -
      Short76.cost N < ((Band59.short N).card:ℝ) := by
  have ha := A76N04.short_raw hn he
  unfold Finish67.charge at ha
  unfold Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [ha,B76N16.aggregate hn,B76N16.mixed12 hn he,B76N16.mixed1 hn he,
    B76N16.mixed3 hn he,B76N13.joint45 hn he,Next75A19.mixed_lower_log hn he,
    QuarticEnvelope74.bound hn he,Rank75.priced hn he,P13.hpos (above hn),hq]

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.62876351077119910 * H N + 0.6362587925065194 * (H N / Real.log N) -
      (3592432402273/119878800000 + 9) * totalErr N -
      Short76.cost N < ((Band59.short N).card:ℝ) := by
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [before hn he,R71A13.triples_with_log_finer hn he,hq]

theorem weighted (hn : threshold ≤ N) (he : Even N) :
    2.75602738913565274 * H N + 2.70467078379207 * (H N / Real.log N) -
      19.298275 * totalErr N - (3891/1424) * Base58.triples N < Clip76.mass N := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hu := (le_max_left _ _).trans (Next75A17.pure_bounds hn he).1
  have hv := hu.trans (Next75A17.pure_bounds hn he).2
  unfold Clip76.mass
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 0.178)]
  linarith only [Shared76.common hn he,Clip76.clean_sum hn,Clip76.signed hn he,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N),ht,hm,hu,hv,
    Next75A17.joint_error hn he,R70A12.marked_le N]

theorem three (hn : threshold ≤ N) (he : Even N) :
    2.6993048997 * H N - 27.50 * totalErr N < ((Support76.three N).card:ℝ) := by
  refine lt_of_lt_of_le ?_ ((Clip76.cap_mass N).trans
    (Nat.cast_le.mpr (card_le_card (Support76.three_subset N))))
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [weighted hn he,R71A10.explicit_sharp hn he,ht,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem joined (hn : threshold ≤ N) (he : Even N) :
    3.36429796132411834 * H N + 3.32 * (H N / Real.log N) -
      50.069 * totalErr N - Short76.cost N <
        Clip76.mass N + ((Band59.short N).card:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [hp,ht,div_nonneg hp.le (Real.log_natCast_nonneg N),
    weighted hn he,before hn he,R71A13.triples_with_log_finer hn he]

theorem count (hn : threshold ≤ N) (he : Even N) :
    3.36429796132411834 * H N + 3.32 * (H N / Real.log N) -
      50.069 * totalErr N - Short76.cost N - Clip76.burden N < (D b170 N:ℝ) := by
  linarith only [joined hn he,Clip76.alone hn]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.1311666966050163 * H N + 3.32 * (H N / Real.log N) -
      69.49 * totalErr N - Short76.combined N < (D b170 N:ℝ) := by
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold Short76.combined
  linarith only [joined hn he,Clip76.combine hn,A76N18.short_lower hn he,ht,P13.hpos (above hn)]

theorem support : ∀ᶠ N : ℕ in atTop, Even N →
    2.6993048996 * H N < ((Support76.three N).card:ℝ) ∧
    3.3252167506 * H N < ((Support76.three N ∪ Support76.four N).card:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  rw [card_union_of_disjoint (Support76.disjoint N),Nat.cast_add]
  have ht := three hn he
  have hp := P13.hpos (above hn)
  have hs := Band55.small_error hn hb
  exact ⟨by linarith only [ht,hp,hs],by linarith only [ht,hp,hs,Support76.small hn he]⟩

#print axioms combined
#print axioms support
end Article169.Fusion76
