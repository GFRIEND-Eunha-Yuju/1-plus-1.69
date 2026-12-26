import Route60.Window60
import Route60.Q06
import Route60.Q12
import Route60.Q16
import Route60.Q19

/-! Recombine the six pair coefficients before applying their lower estimates.
The last three count routes are sufficient conditions, not unconditional counts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.Pool60
open Finset Sift Base59 Filter
open private Article169.BQ12.cancel Article169.BQ12.incl Article169.BQ12.labels from Route60.Q12
variable {N : ℕ}

theorem second (N : ℕ) : BQ16.cross N 0 2 = Anchor57.block N 2 := by
  rw [BQ13.block_hits N (by decide : 2 ≠ 0)]
  rfl

theorem rebate (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    11.73625059283 * H N < BP16.refund N := by
  linarith only [BQ16.grouped hn,BQ07.identity hn,BQ08.mixed_lower hn he,
    BP08.explicit_lower hn he,Direct60.mixed_lower hn he hb,second N,BQ11.two hn he hb,
    BQ16.pair11 hn he,BQ16.pair12 hn he,BP17.explicit000 hn he,
    BP17.explicit_all hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    60.91243913292 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [Integrated56.root hn he hb,BE15.singles hn he hb,BN05.pair_bound hn he,
    BP17.explicit000 hn he,Band55.small_error hn hb,rebate hn he hb,P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    60.91243913292 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  have h : 0 ≤ Third58.refund N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [full hn he hb,h]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.85744223 := by
  refine ⟨(small N ordinary).card,?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb,P13.hpos (above hn)]

theorem reprice (hn : threshold ≤ N) :
    (∑ p ∈ Angle.live N, BQ12.reserve N p) +
      (9.4572329 * Duo55.moments N +
        7.5238993 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2:ℝ)) -
        7.4553785 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3:ℝ)) -
        13.5534728 * Base58.triples N) ≤ BP16.refund N := by
  refine le_trans (add_le_add (sum_le_sum_of_subset_of_nonneg (Article169.BQ12.incl hn)
    fun _ hp _ => BQ12.reserve_nonneg hp) le_rfl) ?_
  rw [BP16.refund,Duo55.moments,Base58.triples,mul_sum,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine le_of_eq (sum_congr rfl fun p hp => ?_)
  rw [BN01.card hn hp]
  simp only [BQ12.reserve,Article169.BQ12.labels,BP16.gain]
  push_cast
  ring

theorem gap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + 5.3207547 * Third58.refund N -
      sumAP N (small N ordinary) (Joint.combined N) < 114.494803631 * H N := by
  have h : 9.03600782940 * H N + (∑ p ∈ Angle.live N, BQ12.reserve N p) <
      BP16.refund N := by
    linarith only [reprice hn,BQ08.mixed_lower hn he,BP08.explicit_lower hn he,
      BP17.explicit000 hn he,BP17.explicit_all hn he,Band55.small_error hn hb,P13.hpos (above hn)]
  rw [← BP16.ledger hn]
  linarith only [Article169.BQ12.cancel hn he,Integrated56.root hn he hb,BE15.singles hn he hb,
    BN05.pair_bound hn he,BP17.explicit000 hn he,Band55.small_error hn hb,h,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    60.91243913292 * H N < sumAP N (small N ordinary) (Joint.combined N) ∧
    Joint.Pooled N 1.85744223 ∧
    (OffDiagonal.count N:ℝ) ≤ 5.253439218 * H N ∧
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + BQ12.credit N ≤ 186.819001 * H N ∧
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + 5.3207547 * Third58.refund N -
      sumAP N (small N ordinary) (Joint.combined N) < 114.494803631 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold,BQ06.eventual] with N hb hn ho he
  exact ⟨lower hn he hb,pooled hn he hb,(ho he).1,BQ12.joint hn he hb,gap hn he hb⟩

theorem candidates (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.58584965117 * H N < ((BQ19.positive N).card:ℝ) := by
  linarith only [BQ19.capped hn he hb,BQ19.positive_eq hn,BP09.clean hn,BQ15.bonus hn he hb,
    BP19.tailLoss_nonneg N,BP19.clippedLoss_nonneg N 3,BP19.clippedLoss_nonneg N 4,
    P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N - 5.3207547 * Third58.refund N ≤ 60.91237722627 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold Sharp54.bill at h
  exact lt_of_lt_of_le (by linarith only [h,full hn he hb,P13.hpos (above hn)])
    (Sharp54.account hn)

def sufficient (N : ℕ) : Prop :=
  Sharp54.bill N - 5.3207547 * Third58.refund N ≤ 60.91237722627 * H N ∨
  Shift59.shiftedNet N 0.2945 ≤ 0.73315721247 * H N ∨
  ((active N 3).card:ℝ) + ((active N 4).card:ℝ) ≤ 0.58584621191 * H N

theorem combine (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : sufficient N) : (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h|h
  · exact count hn he hb h
  · exact Window60.count hn he hb h (by norm_num [Band59.index,b170])
  · refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170])))
    linarith only [h,candidates hn he hb,BQ19.support_card hn,P13.hpos (above hn)]

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N → sufficient N →
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∧ LL b170 N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he h
  have hc := combine hn he hb h
  exact ⟨hc,(P02.D_iff (by norm_num [b170]) (by norm_num [b170]) N).mp
    (positive_count (above hn) (by norm_num : (0:ℝ) < 3439258/10^12) hc)⟩

theorem article (h : ∀ N, Even N → threshold ≤ N →
    Prefix54.Uniform N ∧ sufficient N) : Statement312 := by
  intro N he hn
  exact combine hn he (h N he hn).1 (h N he hn).2

end Article169.Pool60
