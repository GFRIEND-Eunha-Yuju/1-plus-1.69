import Triples74
import RefundTail74
import R74CommonScale

/-! Apply RefundTail74 to the 144-cell common-scale proof. The refund
enters the tail inequality once. No separate refund credit is used. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.Triples74Refund
open Finset Filter Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
variable {N : ℕ}

/-- The common scale still has a positive net coefficient. -/
theorem combined (hn : threshold ≤ N) (he : Even N) :
    7.296846177156140977267918 * H N + 0.21215630869160560830 * (H N / log N) +
      4.3635824526659232536982133520 * (T09.X N * Q11.density (small N ordinary)) +
      3.169811299999 * R70A12.markedErr N -
      11.4294179 * Quartic70.fourth N - 359.97121000000418 * totalErr N ≤
        sumAP N (small N ordinary) (Joint.combined N) := by
  have anchor :
      0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
        3 * totalErr N ≤
        ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    R70A08.price00 hn he
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [RefundTail74.moments hn, Rows70.reserved hn he, anchor,
    R66A08.pair01 hn he, R66A08.pair02 hn he, Rect64.pair11 hn he,
    Rect64.pair12 hn he, Rect64.pair22 hn he, R74TailSieve.mixed hn he,
    R70A12.root_complement hn he, R70A12.singles_marked hn he,
    Triples74.triples_mass hn he, R74TriplePooled.all_mass hn he]

/-- Apply the fourth-moment bound after the tail comparison. -/
theorem signed (hn : threshold ≤ N) (he : Even N) :
    63.574907419762040542151449306862 * H N +
      56.51257606934981923865407962019224126426575764394160 * (H N / log N) +
      3.169811299999 * R70A12.markedErr N - 404.54593981000418 * totalErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [combined hn he, R74CommonScale.fourth hn he, R71A08.base_tight hn he,
    P13.hpos (above hn), Band55.total_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem sharp_sum_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.574907419762040542151449306861 * H N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [signed hn he, Band55.small_error hn hb, hm, hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.70952732500658742075 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [sharp_sum_lower hn he hb, P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    63.574907419762040542151449306861 * H N < Budget64.S N ∧
    Joint.Pooled N 1.70952732500658742075 ∧ Budget64.rowFee N ≤ 1.70952732500658742075 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨sharp_sum_lower hn he hb, pooled hn he hb, (Budget64.exact_rows hn _).mp (pooled hn he hb)⟩

theorem comparison :
    (1.70952732500658742075 : ℝ) < 1.7095273605094952 ∧
      (0.17152785011857357334 : ℝ) <
        (R - 18 * 1.699998) - 63.574907419762040542151449306861 := by
  norm_num [R]

#print axioms combined
#print axioms signed
#print axioms sharp_sum_lower
#print axioms pooled
#print axioms eventual
#print axioms comparison
end Article169.Triples74Refund
