import Mix66

/-! Aggregate both mixed third moments. The coefficients of all six pair
moments remain positive after subtracting Base58.weighted. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Pool66
open Finset Filter Sift Charge55
variable {N : ℕ}

theorem net (hn : threshold ≤ N) (he : Even N) :
    7.019540424680 * H N - 280 * totalErr N ≤ BP16.refund N - Base58.weighted N := by
  rw [R64A01.price hn,Pool64.first_cross,Pool60.second]
  have hm := Mix66.moments hn
  rw [Pool64.first_cross,Pool60.second] at hm
  linarith only [hm, BP08.explicit_lower hn he, BQ11.explicit_one hn he,
    BQ11.explicit_two hn he, Rect64.pair11 hn he, Rect64.pair12 hn he,
    Rect64.pair22 hn he, BP17.explicit000 hn he, BP17.explicit_all hn he,
    BQ17.missed_explicit hn he,BQ14.side_explicit hn he,
    P13.hpos (above hn), show 0 ≤ totalErr N by unfold totalErr; positivity]

theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.495148186998 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [Integrated56.root hn he hb,
    BE15.singles_of_density hn he (by norm_num) (BD10.density hn he), net hn he,
    BP17.explicit000 hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.495148186998 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  have h : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith only [full hn he hb,h]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.769513949050 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N - 5.3207547 * Third58.refund N ≤ 62.495086280353 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold Sharp54.bill at h
  exact lt_of_lt_of_le (by linarith only [h,full hn he hb,P13.hpos (above hn)])
    (Sharp54.account hn)

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    62.495148186998 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) ∧ Joint.Pooled N 1.769513949050 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨full hn he hb,pooled hn he hb⟩

#print axioms net
#print axioms eventual
#print axioms count
end Article169.Pool66
