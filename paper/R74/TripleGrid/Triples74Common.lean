import Triples74
import R74CommonScale

/-! Substitute the 144-cell first-band bound in the common-scale argument
of R74CommonScale, retaining its fourth-moment credit. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.Triples74Common
open Finset Filter Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
variable {N : ℕ}

/-- The common scale still has a positive net coefficient. -/
theorem combined (hn : threshold ≤ N) (he : Even N) :
    7.296846177156140977267918 * H N + 0.21215630869160560830 * (H N / log N) +
      4.3635824526659232536982133520 * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N -
      16.7501726 * Quartic70.fourth N - 359.97121000000418 * totalErr N ≤
        sumAP N (small N ordinary) (Joint.combined N) := by
  have anchor :
      0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
        3 * totalErr N ≤
        ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    R70A08.price00 hn he
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Tail70.moments hn, Rows70.reserved hn he, anchor,
    R66A08.pair01 hn he, R66A08.pair02 hn he, Rect64.pair11 hn he,
    Rect64.pair12 hn he, Rect64.pair22 hn he, R74TailSieve.mixed hn he,
    R70A12.root_complement hn he, R70A12.singles_marked hn he,
    Triples74.triples_mass hn he, R74TriplePooled.all_mass hn he]

/-- Keep the surplus refund after using 4/11, and the marked error credit. -/
theorem signed (hn : threshold ≤ N) (he : Even N) :
    63.568283767936023469063109627566 * H N +
      56.512575430298383221234627625161501225296806442484 * (H N / log N) +
      5.3207547 * (Third58.refund N - 4 / 11 * Quartic70.fourth N) +
      3.169811299999 * R70A12.markedErr N - 417.751085565458726 * totalErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [combined hn he, R74CommonScale.fourth hn he, R71A08.base_tight hn he,
    P13.hpos (above hn), Band55.total_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem sharp_sum_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.568283767936023469063109627565 * H N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  have hr : (4 / 11 : ℝ) * Quartic70.fourth N ≤ Third58.refund N := by
    simpa only [R64A01.moment, Quartic70.fourth, Nat.cast_sum] using
      (le_max_left _ _).trans (R64A01.refund_floor hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [signed hn he, Band55.small_error hn hb, hr, hm, hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.70989530566358836925 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [sharp_sum_lower hn he hb, P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.70989530566358836925 ∧ Budget64.rowFee N ≤ 1.70989530566358836925 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨pooled hn he hb, (Budget64.exact_rows hn _).mp (pooled hn he hb)⟩

theorem comparison :
    (1.70989530566358836925 : ℝ) < 1.709895341166445926 ∧
      (0.17815150194459064643 : ℝ) <
        (R - 18 * 1.699998) - 63.568283767936023469063109627565 := by
  norm_num [R]

#print axioms combined
#print axioms signed
#print axioms sharp_sum_lower
#print axioms pooled
#print axioms eventual
#print axioms comparison
end Article169.Triples74Common
