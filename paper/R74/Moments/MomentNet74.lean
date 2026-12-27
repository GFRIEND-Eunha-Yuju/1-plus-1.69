import MomentSwitch74

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.MomentNet74
open Finset Filter Sift Charge55 BQ16 Fine66
variable {N : ℕ}

-- Joint bound. The improvement concerns the sum of the two refunds.
theorem moments (hn : threshold ≤ N) :
    16.9811322 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      15.8540880 * cross N 0 1 + 15.5507861 * cross N 0 2 +
      20.7169813 * diag N 1 + 9.8490564 * cross N 1 2 + 9.4572329 * diag N 2 -
      5.2213660 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      3.0792166 * BQ14.sideTriples N - 6.5195513 * Base58.triples N -
      3.5637923 * tri N 0 1 - 9.8855100 * tri N 1 0 -
      4.6163702 * cube N 1 - 2.1712685 * tri N 1 2 -
      7.9385194 * tri N 2 0 - 3.9004695 * tri N 2 1 -
      11.4294179 * Quartic70.fourth N + Tail70.reserve N ≤
      BP16.refund N + 5.3207547 * Third58.refund N := by
  rw [Tail70.exact]
  simp only [BQ16.diag, BQ16.cross, Base58.triples, Quartic70.fourth, tri, cube,
    BQ14.sideTriples, BP16.refund, Third58.refund, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  simp only [Base60.b, Base60.h, Base60.a, countAt, BN01.card hn hp,
    BN01.band_card hp (by decide : 0 < 16), BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16)]
  have h := Int.cast_le (R := ℝ) |>.mpr (MomentSwitch74.point hp)
  dsimp only [Tail70.gain] at h
  push_cast at h
  linarith only [h]

theorem net (hn : threshold ≤ N) (he : Even N) :
    8.08617230890588 * H N - 6.5195513 * Base58.triples N -
      11.4294179 * Quartic70.fourth N - 400 * totalErr N ≤
      BP16.refund N + 5.3207547 * Third58.refund N - Base58.weighted N := by
  have hp := P13.hpos (above hn)
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  rw [R64A01.price hn]
  linarith only [moments hn, MomentTail74.reserve hn he, R71A08.anchor_full_tight hn he,
    R66A08.pair01 hn he, R66A08.pair02 hn he, Rect64.pair11 hn he,
    Rect64.pair12 hn he, Rect64.pair22 hn he, R71A11.explicit_all_refined hn he,
    R71A09.side_explicit hn he, R70A16.tri01 hn he, R70A16.tri10 hn he,
    R70A16.cube1 hn he, R70A16.tri12 hn he, R70A16.tri20 hn he,
    R70A16.tri21 hn he, hp, div_pos hp hl, Band55.total_nonneg N]

def debit (N : ℕ) : ℝ :=
  11.840306 * Base58.triples N + 11.4294179 * Quartic70.fourth N + 419 * totalErr N

theorem raw (hn : threshold ≤ N) (he : Even N) :
    63.84305664619988 * H N + 232.190749692 * (H N / Real.log N) - debit N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  rw [← BP16.ledger hn]
  unfold debit
  linarith only [R70A12.root_singles hn he, net hn he, hm, Band55.total_nonneg N]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.57490668922272 * H N + 232.190749692 * (H N / Real.log N) <
      sumAP N (small N ordinary) (Joint.combined N) := by
  have h := raw hn he
  unfold debit at h
  linarith only [h, R71A14.bound_refined hn he, R71A10.explicit_sharp hn he,
    Band55.small_error hn hb, P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.709527365592106 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  have hp := P13.hpos (above hn)
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  linarith only [lower hn he hb, hp, div_pos hp hl]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N 1.709527365592106 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact pooled hn he hb

theorem pooled_of_debit (hn : threshold ≤ N) (he : Even N) (e : ℝ)
    (h : debit N ≤ (63.84305664619988 - (R - 18 * e)) * H N +
      232.190749692 * (H N / Real.log N)) : Joint.Pooled N e := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  linarith only [h, raw hn he]

-- The joint refund has been used once. This version charges the original bill.
theorem count_of_bill (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N ≤ 63.57484478256 * H N + 232.190749692 * (H N / Real.log N)) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  apply Ledger65.count hn
  have hi := Ledger65.invariant N false
  unfold Budget64.S at hi
  unfold Ledger65.Paid
  have hp := P13.hpos (above hn)
  linarith only [h, hi, lower hn he hb, mul_lt_mul_of_pos_right margin.2 hp, hp]

end Article169.MomentNet74
