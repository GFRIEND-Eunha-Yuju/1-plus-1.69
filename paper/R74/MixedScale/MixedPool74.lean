import MixedScale74
import Pool74

/-! Apply the joint triple estimate to the Pair74 reserve and Tail74 moments. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.MixedScale74
open Finset Filter Real Sift Charge55 Duo55
variable {N : ℕ}

theorem all_scaled (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.025164090197377 * mass N + 3 * totalErr N := by
  rw [BG17.moments_eq hn]
  exact (BM17.sieve hn he (Subset.refl _)).trans
    (add_le_add (R71A11.main_all_refined hn he) le_rfl)

/-- Sum the signed coefficients before applying the mass lower bound. -/
theorem shared (hn : threshold ≤ N) (he : Even N) :
    13.2393800139946548692793446 * H N +
      2.4845764582576093904840845060330576554 * (H N / log N) +
      (7528591013084847561257267149 / 1875000000000000000000000000) * mass N +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N -
      368.90420910000018 * totalErr N ≤
        sumAP N (small N ordinary) (Joint.combined N) := by
  have hp := priced hn he
  have ha := all_scaled hn he
  unfold mass at hp ha ⊢
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Tail74.moments hn, Pool74.reserve_lower hn he,
    R71A08.anchor_full_tight hn he, R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R70A12.root_complement hn he, R70A12.singles_marked hn he, hp, ha]

theorem raw (hn : threshold ≤ N) (he : Even N) :
    65.04547757611272036526 * H N + 54.29067402032386 * (H N / log N) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N -
      368.90420910000018 * totalErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  have hs := shared hn he
  unfold mass at hs
  have h := P13.hpos (above hn)
  linarith only [hs, R71A08.base_tight hn he, h, div_nonneg h.le (log_natCast_nonneg N)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    65.04547757611272036525 * H N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hr : 0 ≤ Third58.refund N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [raw hn he, Band55.small_error hn hb, hp,
    div_nonneg hp.le (log_natCast_nonneg N), hm, hr]

theorem pooled_of_le (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    {e : ℝ} (h : 1.627828982987105209 ≤ e) : Joint.Pooled N e := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  have hp := P13.hpos (above hn)
  linarith only [lower hn he hb, hp, mul_le_mul_of_nonneg_right h hp.le]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.627828982987105209 :=
  pooled_of_le hn he hb le_rfl

theorem row_fee (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Budget64.rowFee N ≤ 1.627828982987105209 :=
  (Budget64.exact_rows hn _).mp (pooled hn he hb)

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.627828982987105209 ∧ Joint.Pooled N 1.699998 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨pooled hn he hb, pooled_of_le hn he hb (by norm_num)⟩

theorem improvement :
    (1.627829100662 : ℝ) - 1.627828982987105209 = 0.000000117674894791 ∧
    1.29904230623210 < 65.04547757611272036525 - (R - 18 * 1.699998) := by
  norm_num [R]

/-- The other expenses in the count are still required. -/
theorem count_of_pending (hn : threshold ≤ N) (he : Even N)
    (ht : Peak66.pending N + 368.90420910000018 * totalErr N ≤
      65.04541566945072036 * H N) :
    (3439258 : ℝ)/10^12 * H N < (D b170 N : ℝ) := by
  apply Ledger65.count hn
  have hp := P13.hpos (above hn)
  have hq : H N / log N ≤ H N / 10^20 :=
    div_le_div_of_nonneg_left hp.le (by positivity) (by linarith only [K15.huge hn])
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hi := Ledger65.invariant N false
  unfold Budget64.S at hi
  unfold Ledger65.Paid
  unfold Peak66.pending at ht
  linarith only [ht, hi, raw hn he, hq, hm, hp, mul_lt_mul_of_pos_right margin.2 hp]

end Article169.MixedScale74
