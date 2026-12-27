import R74CommonScale
import R74JointInput

/-!
Combine the joint-refund moment inequality with the unrounded fourth price.
The lower bound keeps the residuals of the ordinary scale, both triple
bounds, the fourth bound, the marked error and the prefix error.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.R74JointScale
open Finset Filter Real Sift Duo55 Charge55
variable {N : ℕ}

def floorCoeff : ℝ :=
  63.574906780710604524092945875813550516 - 404.54593981000418 / 10^139

def gains (N : ℕ) : ℝ :=
  let x := T09.X N * Q11.density (small N ordinary)
  let allTriples := ∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)
  56.512575430298383221234627625161501225296806442484 * (H N / log N) +
    3.169811299999 * R70A12.markedErr N +
    4.363582403136032634567059480 *
      (x - 12.9023389317 * (H N + 0.999999999999 * (H N / log N))) +
    5.221366 * (0.025164090197377 * x + 3 * totalErr N - allTriples) +
    11.840306 * (0.001608923366003996712 * x + 3 * totalErr N - Base58.triples N) +
    11.4294179 * (0.00195622544422095942709933 * H N + 3.9 * totalErr N -
      Quartic70.fourth N) +
    404.54593981000418 * (H N / 10^139 - totalErr N)

/-- Each displayed gain is nonnegative. The logarithmic term is positive. -/
theorem gains_pos (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0 < gains N := by
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hl : 0 < log N := by linarith only [K15.huge hn]
  unfold gains
  dsimp only
  linarith only [div_pos (P13.hpos (above hn)) hl, hm, R71A08.base_tight hn he,
    R74TriplePooled.all_mass hn he, R74Triple36.triples_mass hn he,
    R74CommonScale.fourth hn he, Band55.small_error hn hb]

/-- No prefix assumption. The price of e cancels with the last margin. -/
theorem lower (hn : threshold ≤ N) (he : Even N) :
    floorCoeff * H N + gains N ≤ sumAP N (small N ordinary) (Joint.combined N) := by
  have anchor :
      0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
        3 * totalErr N ≤
        ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    R70A08.price00 hn he
  rw [← BP16.ledger hn, R64A01.price hn]
  unfold floorCoeff gains
  dsimp only
  linarith only [R74JointInput.moments hn, Rows70.reserved hn he, anchor,
    R66A08.pair01 hn he, R66A08.pair02 hn he, Rect64.pair11 hn he,
    Rect64.pair12 hn he, Rect64.pair22 hn he, R74TailSieve.mixed hn he,
    R70A12.root_complement hn he, R70A12.singles_marked hn he]

theorem pooled_of_gains (hn : threshold ≤ N) (he : Even N) {er : ℝ}
    (hg : (R - 18 * er - floorCoeff) * H N ≤ gains N) : Joint.Pooled N er := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  linarith only [lower hn he, hg]

theorem sharp_sum_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    floorCoeff * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [lower hn he, gains_pos hn he hb]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.709527360509444978 := by
  apply pooled_of_gains hn he
  exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num [R, floorCoeff])
    (P13.hpos (above hn)).le).trans (gains_pos hn he hb).le

theorem eventual_threshold :
    ∃ n₀ : ℕ, threshold ≤ n₀ ∧ ∀ N : ℕ, n₀ ≤ N → Even N →
      Joint.Pooled N 1.709527360509444978 ∧ Budget64.rowFee N ≤ 1.709527360509444978 := by
  obtain ⟨n, hu⟩ := eventually_atTop.1 Prefix54.eventual
  refine ⟨max n threshold, le_max_right _ _, ?_⟩
  intro N h he
  have hn : threshold ≤ N := (le_max_right _ _).trans h
  have hs := pooled hn he (hu N ((le_max_left _ _).trans h))
  exact ⟨hs, (Budget64.exact_rows hn _).mp hs⟩

/-- The following sufficient gain is still open for the actual sieve. -/
theorem target_of_gains (hn : threshold ≤ N) (he : Even N)
    (hg : 0.171528489170009592 * H N ≤ gains N) : Joint.Pooled N 1.699998 := by
  exact pooled_of_gains hn he
    ((mul_le_mul_of_nonneg_right (by norm_num [R, floorCoeff])
      (P13.hpos (above hn)).le).trans hg)

/-- A single sufficient budget for the two third moments. No separate
improvement to either of their individual upper bounds is assumed here. -/
theorem target_of_weighted_triples (hn : threshold ≤ N) (he : Even N)
    (hb : Prefix54.Uniform N)
    (ht : 5.221366 * (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) +
        11.840306 * Base58.triples N ≤
      1.769513184721563297 * H N + 51.185016 * totalErr N) :
    Joint.Pooled N 1.699998 := by
  apply target_of_gains hn he
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hp := P13.hpos (above hn)
  unfold gains
  dsimp only
  linarith only [ht, hp, div_nonneg hp.le (log_natCast_nonneg N), hm,
    R71A08.base_tight hn he, R74CommonScale.fourth hn he, Band55.small_error hn hb]

theorem comparison :
    (1.709527360509496 : ℝ) - 1.709527360509444978 = 0.000000000000051022 ∧
      0.171528489170009591 < R - 18 * 1.699998 - floorCoeff ∧
      R - 18 * 1.699998 - floorCoeff < 0.171528489170009592 := by
  norm_num [R, floorCoeff]

#print axioms gains_pos
#print axioms lower
#print axioms pooled_of_gains
#print axioms sharp_sum_lower
#print axioms pooled
#print axioms eventual_threshold
#print axioms target_of_gains
#print axioms target_of_weighted_triples
#print axioms comparison
end Article169.R74JointScale

