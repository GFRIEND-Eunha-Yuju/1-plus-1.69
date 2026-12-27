import Rect64
import R64A01
import R64A02
import R64A10

/-! Use the identity for the six tariffs before applying the secondary-band
rectangle bounds. The retained-reserve argument is a separate estimate and
uses the original six prices. It does not spend the repricing gain twice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.Pool64
open Finset Filter Sift Charge55
open private Article169.R64A10.shared Article169.R64A10.balance from R64A10
open private Article169.BQ12.incl from Route60.Q12
variable {N : ℕ}

theorem first_cross (N : ℕ) : BQ16.cross N 0 1 = Anchor57.block N 1 := by
  rw [BQ13.block_hits N (by decide : 1 ≠ 0)]
  rfl

theorem secondary (hn : threshold ≤ N) (he : Even N) :
    0.32421158091 * H N - 9 * totalErr N ≤ Base60.sidePairs N := by
  rw [BQ16.sidePairs_eq]
  linarith only [Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he]

theorem net (hn : threshold ≤ N) (he : Even N) :
    6.671496762333 * H N - 250 * totalErr N ≤ BP16.refund N - Base58.weighted N := by
  rw [R64A01.price hn,first_cross,Pool60.second]
  have hm := R64A02.moments hn
  rw [first_cross,Pool60.second] at hm
  linarith only [hm, BP08.explicit_lower hn he, BQ11.explicit_one hn he,
    BQ11.explicit_two hn he, Rect64.pair11 hn he, Rect64.pair12 hn he,
    Rect64.pair22 hn he, BP17.explicit000 hn he, BP17.explicit_all hn he,
    P13.hpos (above hn), show 0 ≤ totalErr N by unfold totalErr; positivity]

theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.147104524651 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [Integrated56.root hn he hb,
    BE15.singles_of_density hn he (by norm_num) (BD10.density hn he), net hn he,
    BP17.explicit000 hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.147104524651 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  have h : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith only [full hn he hb,h]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.788849708069 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb,P13.hpos (above hn)]

theorem gap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + 5.3207547 * Third58.refund N -
      sumAP N (small N ordinary) (Joint.combined N) < 110.409900679255 * H N := by
  have hr := sum_le_sum_of_subset_of_nonneg (f := Article169.R64A10.reserve N)
    (Article169.BQ12.incl hn) (fun _ hp _ ↦ Article169.R64A10.reserve_nonneg hp)
  have hm := Article169.R64A10.balance hn
  rw [first_cross,Pool60.second] at hm
  rw [← BP16.ledger hn,R64A01.price hn,first_cross,Pool60.second]
  linarith only [Article169.R64A10.shared hn he,hr,hm,Integrated56.root hn he hb,
    BE15.singles_of_density hn he (by norm_num) (BD10.density hn he),
    BP08.explicit_lower hn he,BQ11.explicit_one hn he,BQ11.explicit_two hn he,
    Rect64.pair11 hn he,Rect64.pair12 hn he,Rect64.pair22 hn he,
    BP17.explicit000 hn he,BP17.explicit_all hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    62.147104524651 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) ∧
    Joint.Pooled N 1.788849708069 ∧
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + 5.3207547 * Third58.refund N -
      sumAP N (small N ordinary) (Joint.combined N) < 110.409900679255 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨full hn he hb, pooled hn he hb, gap hn he hb⟩

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N - 5.3207547 * Third58.refund N ≤ 62.147042618006 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold Sharp54.bill at h
  exact lt_of_lt_of_le (by linarith only [h,full hn he hb,P13.hpos (above hn)])
    (Sharp54.account hn)

#print axioms net
#print axioms eventual
#print axioms count
end Article169.Pool64
