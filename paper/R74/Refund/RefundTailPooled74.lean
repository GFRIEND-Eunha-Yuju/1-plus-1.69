import RefundTail74
import R74TriplePooled

/-! Combine the first-band refund with the fourth-moment charge before
estimating either, then normalize the shared mass of the two triple sums. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.RefundTailPooled74
open Finset Filter Sift Real Charge55 Duo55
variable {N : ℕ}

theorem joint_tail (hn : threshold ≤ N) (he : Even N) :
    9.75906411730671707 * H N + 2.69673276694921499878 * (H N / log N) -
      5.2213660 * (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) -
      6.5195513 * Base58.triples N - 336 * totalErr N ≤
      BP16.refund N - Base58.weighted N + 5.3207547 * Third58.refund N := by
  have he0 : 0 ≤ totalErr N := by unfold totalErr; positivity
  rw [R64A01.price hn]
  linarith only [RefundTail74.moments hn, Rows70.reserved hn he,
    R71A08.anchor_full_tight hn he, R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R74TailSieve.mixed hn he, R71A14.bound_refined hn he, he0,
    P13.hpos (above hn), div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem joint_mass (hn : threshold ≤ N) (he : Even N) :
    9.75906411730671707 * H N + 2.69673276694921499878 * (H N / log N) +
      4.171014491890445124724926128 * (T09.X N * Q11.density (small N ordinary)) +
      3.169811299999 * R70A12.markedErr N - 406 * totalErr N ≤
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  have he0 : 0 ≤ totalErr N := by unfold totalErr; positivity
  linarith only [joint_tail hn he, R70A12.root_complement hn he,
    R70A12.singles_marked hn he, R74Triple36.triples_mass hn he,
    R74TriplePooled.all_mass hn he, he0]

theorem sum_with_error (hn : threshold ≤ N) (he : Even N) :
    63.5749067807097011 * H N + 56.51257543029838 * (H N / log N) +
      3.169811299999 * R70A12.markedErr N - 406 * totalErr N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  have hp := P13.hpos (above hn)
  linarith only [joint_mass hn he, R71A08.base_tight hn he, hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.574906780709701 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [sum_with_error hn he, Band55.small_error hn hb, hp,
    div_nonneg hp.le (log_natCast_nonneg N), hm]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.7095273605094952 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb, P13.hpos (above hn)]

theorem row_fee (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Budget64.rowFee N ≤ 1.7095273605094952 :=
  (Budget64.exact_rows hn _).mp (pooled hn he hb)

theorem eventual : ∀ᶠ n : ℕ in atTop, Even n →
    63.574906780709701 * H n < sumAP n (small n ordinary) (Joint.combined n) ∧
    Joint.Pooled n 1.7095273605094952 ∧ Budget64.rowFee n ≤ 1.7095273605094952 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with n hb hn he
  exact ⟨lower hn he hb, pooled hn he hb, row_fee hn he hb⟩

theorem comparison :
    0.171528489170913 < R - 18 * 1.699998 - 63.574906780709701 ∧
    R - 18 * 1.699998 - 63.574906780709701 < 0.171528489170914 ∧
    (1.7095273605094952 : ℝ) < 1.709895341166445926 := by
  norm_num [R]

#print axioms joint_tail
#print axioms joint_mass
#print axioms sum_with_error
#print axioms lower
#print axioms pooled
#print axioms row_fee
#print axioms eventual
#print axioms comparison
end Article169.RefundTailPooled74

