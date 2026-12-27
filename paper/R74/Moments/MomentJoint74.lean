import MomentNet74
import R74TriplePooled

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.MomentJoint74
open Finset Filter Sift Charge55 Real Duo55
variable {N : ℕ}

-- Apply the quartic upper bound only after the two refunds are combined.
theorem net (hn : threshold ≤ N) (he : Even N) :
    9.7590641173067170712402626 * H N +
      2.69673276694921499878 * (H N / log N) -
      5.221366 * (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) -
      6.5195513 * Base58.triples N - 335.360923810004 * totalErr N ≤
      BP16.refund N + 5.3207547 * Third58.refund N - Base58.weighted N := by
  rw [R64A01.price hn]
  linarith only [MomentNet74.moments hn, Rows70.reserved hn he,
    R71A08.anchor_full_tight hn he, R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R74TailSieve.mixed hn he, R71A14.bound_refined hn he, Band55.total_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem shared (hn : threshold ≤ N) (he : Even N) :
    9.7590641173067170712402626 * H N + 2.69673276694921499878 * (H N / log N) +
      4.171014491890445124724926128 * (T09.X N * Q11.density (small N ordinary)) +
      3.169811299999 * R70A12.markedErr N - 404.54593981000418 * totalErr N ≤
        sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [net hn he, R70A12.root_complement hn he,
    R70A12.singles_marked hn he, R74Triple36.triples_mass hn he,
    R74TriplePooled.all_mass hn he]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.574906780709701 * H N + 56.51257543029838 * (H N / log N) <
      sumAP N (small N ordinary) (Joint.combined N) := by
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [shared hn he, R71A08.base_tight hn he, hp, hm,
    Band55.small_error hn hb, div_nonneg hp.le (log_natCast_nonneg N)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.709527360509496 := by
  have hp := P13.hpos (above hn)
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb, hp, div_nonneg hp.le (log_natCast_nonneg N)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.709527360509496 ∧ Budget64.rowFee N ≤ 1.709527360509496 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  have h := pooled hn he hb
  exact ⟨h, (Budget64.exact_rows hn _).mp h⟩

theorem improvement :
    (1.71010561582766288 : ℝ) - 1.709527360509496 = 0.00057825531816688 ∧
    (1.710906694 : ℝ) - 1.709527360509496 = 0.001379333490504 ∧
    (63.574906780709701 : ℝ) < R - 18 * 1.699998 := by
  norm_num [R]

theorem count_of_bill (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N ≤ 63.5748448740477 * H N + 56.51257543029838 * (H N / log N)) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  apply Ledger65.count hn
  have hi := Ledger65.invariant N false
  unfold Budget64.S at hi
  unfold Ledger65.Paid
  have hp := P13.hpos (above hn)
  linarith only [h, hi, lower hn he hb, mul_lt_mul_of_pos_right margin.2 hp, hp]

end Article169.MomentJoint74
