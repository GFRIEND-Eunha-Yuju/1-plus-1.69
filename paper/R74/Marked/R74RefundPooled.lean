import R74RefundCredit
import RefundTail74
import R74TriplePooled

/-! Use the marked fourth-moment bound after combining both refunds. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.R74RefundPooled
open Finset Filter Real Sift Charge55 Duo55
variable {N : ℕ}

/-- Gain of the new quartic estimate over charging the original cap at the
joint rate. This does not require the uniform prefix. -/
theorem joint_credit (hn : threshold ≤ N) (he : Even N) :
    0.0016401155718475640172 * H N ≤
      11.4294179 * (R74RefundCredit.cap N - Quartic70.fourth N) := by
  unfold R74RefundCredit.cap
  linarith only [R74Quartic.bound hn he]

theorem net (hn : threshold ≤ N) (he : Even N) :
    9.7607042328785646352574626 * H N +
      2.69673276694921499878 * (H N / log N) -
      5.221366 * (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) -
      6.5195513 * Base58.triples N - 335.360923810004 * totalErr N ≤
      BP16.refund N + 5.3207547 * Third58.refund N - Base58.weighted N := by
  rw [R64A01.price hn]
  have h := joint_credit hn he
  unfold R74RefundCredit.cap at h
  linarith only [RefundTail74.moments hn, Rows70.reserved hn he,
    R71A08.anchor_full_tight hn he, R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R74TailSieve.mixed hn he, h, Band55.total_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem shared (hn : threshold ≤ N) (he : Even N) :
    9.7607042328785646352574626 * H N + 2.69673276694921499878 * (H N / log N) +
      4.171014491890445124724926128 * (T09.X N * Q11.density (small N ordinary)) +
      3.169811299999 * R70A12.markedErr N - 404.54593981000418 * totalErr N ≤
        sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [net hn he, R70A12.root_complement hn he,
    R70A12.singles_marked hn he, R74Triple36.triples_mass hn he,
    R74TriplePooled.all_mass hn he]

theorem raw (hn : threshold ≤ N) (he : Even N) :
    63.57654689628154869 * H N + 56.51257543029838 * (H N / log N) +
      3.169811299999 * R70A12.markedErr N - 404.54593981000418 * totalErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  have hp := P13.hpos (above hn)
  linarith only [shared hn he, R71A08.base_tight hn he, hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.57654689628154868 * H N + 56.51257543029838 * (H N / log N) <
      sumAP N (small N ordinary) (Joint.combined N) := by
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [raw hn he, hm, Band55.small_error hn hb, P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.70943624297772586 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  have hp := P13.hpos (above hn)
  linarith only [lower hn he hb, hp, div_nonneg hp.le (log_natCast_nonneg N)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.70943624297772586 ∧ Budget64.rowFee N ≤ 1.70943624297772586 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  have h := pooled hn he hb
  exact ⟨h, (Budget64.exact_rows hn _).mp h⟩

theorem gap :
    (1.709527360509496 : ℝ) - 1.70943624297772586 = 0.00009111753177014 ∧
    0.16988837359906543 < R - 18 * 1.699998 - 63.57654689628154868 ∧
    R - 18 * 1.699998 - 63.57654689628154868 < 0.16988837359906544 := by
  norm_num [R]

/-- The remaining bill estimate is an explicit hypothesis. -/
theorem count_of_bill (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N ≤ 63.57648498961954 * H N + 56.51257543029838 * (H N / log N)) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  apply Ledger65.count hn
  have hi := Ledger65.invariant N false
  unfold Budget64.S at hi
  unfold Ledger65.Paid
  have hp := P13.hpos (above hn)
  linarith only [h, hi, lower hn he hb, mul_lt_mul_of_pos_right margin.2 hp, hp]

end Article169.R74RefundPooled
