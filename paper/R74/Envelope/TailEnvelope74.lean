import QuarticEnvelope74
import R64A01
import RefundTail74
import R74TriplePooled

/-!
# Comparing the two signed lower bounds at small pooled errors

The parameter e of Joint.Pooled is a sieve error. It is independent of
the exponent b170. Both estimates apply to the same signed sum, so we
take their maximum. The two refunds have already been combined in net70.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.TailEnvelope74
open Finset Filter Sift Charge55
variable {N : ℕ}

/-- Reuse the disjoint error slices with the Tail66 tariffs. -/
theorem reserve66 (hn : threshold ≤ N) (he : Even N) :
    0.241229214935212043454 * H N +
      0.21608977125951787572138321226566 * (H N / Real.log N) -
      3.962264200004 * totalErr N ≤ Tail66.reserve N := by
  rw [Tail66.reserve]
  obtain ⟨hx,hy,hz⟩ := Rows70.joint hn he
  unfold Rows68.a at hx
  unfold Rows68.b at hy
  unfold Rows68.c at hz
  have ha : 0 ≤ R70A07.cost04 N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hb : 0 ≤ R66A05.cost N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hc : 0 ≤ R70A05.cost N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [hx, hy, hz, ha, hb, hc, Rows70.slices hn]

theorem net66 (hn : threshold ≤ N) (he : Even N) :
    9.8280398154621403919294826 * H N +
      2.7006662295171272662054677182987176554 * (H N / Real.log N) -
      5.2125787 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      11.1181745 * Base58.triples N -
      279.435298000004 * totalErr N ≤ BP16.refund N - Base58.weighted N := by
  rw [R64A01.price hn]
  linarith only [Tail66.moments hn, reserve66 hn he,
    R71A08.anchor_full_tight hn he, R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R71A09.side_explicit hn he,
    R70A16.tri01 hn he, R70A16.tri10 hn he,
    R70A16.cube1 hn he, R70A16.tri12 hn he, R70A16.tri20 hn he,
    R70A16.tri21 hn he]

theorem net70 (hn : threshold ≤ N) (he : Even N) :
    9.7814226354162349442102626 * H N +
      2.6967327669492149987840845060330576554 * (H N / Real.log N) -
      5.2213660 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      6.5195513 * Base58.triples N - 11.4294179 * Quartic70.fourth N -
      290.786194000004 * totalErr N ≤
        BP16.refund N + 5.3207547 * Third58.refund N - Base58.weighted N := by
  rw [R64A01.price hn]
  linarith only [RefundTail74.moments hn, Rows70.reserved hn he,
    R71A08.anchor_full_tight hn he, R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R71A09.side_explicit hn he,
    R70A16.tri01 hn he, R70A16.tri10 hn he,
    R70A16.cube1 hn he, R70A16.tri12 hn he, R70A16.tri20 hn he,
    R70A16.tri21 hn he]

def bound66 (N : ℕ) : ℝ :=
  63.89252692822839952845621088047417 * H N +
    56.76515334222932191561942973963636092711952583 * (H N / Real.log N) +
    3.169811299999 * R70A12.markedErr N + 5.3207547 * Third58.refund N -
    16.4389292 * Base58.triples N - 313.07303410000418 * totalErr N

def bound70 (N : ℕ) : ℝ :=
  63.84305672610129317504953084387060 * H N +
    56.75836685758021159553266769167281838715612940 * (H N / Real.log N) +
    3.169811299999 * R70A12.markedErr N - 11.840306 * Base58.triples N -
    11.4294179 * Quartic70.fourth N - 324.45029200000418 * totalErr N

/-- Normalize the shared density once, after collecting its signed coefficient. -/
theorem joined (hn : threshold ≤ N) (he : Even N) :
    max (bound66 N) (bound70 N) ≤ sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  unfold bound66 bound70
  apply max_le
  · linarith only [net66 hn he, R70A12.root_complement hn he, R70A12.singles_marked hn he,
      R74TriplePooled.all_mass hn he, R71A08.base_tight hn he]
  · linarith only [net70 hn he, R70A12.root_complement hn he, R70A12.singles_marked hn he,
      R74TriplePooled.all_mass hn he, R71A08.base_tight hn he]

theorem criterion (hn : threshold ≤ N) (he : Even N) {e : ℝ}
    (h : (R - 18 * e) * H N ≤ max (bound66 N) (bound70 N)) :
    Joint.Pooled N e := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  exact h.trans (joined hn he)

/-- Keep T on the common density scale for the uniform lower bound. -/
theorem raw (hn : threshold ≤ N) (he : Even N) :
    63.57490678070970113522113923470093745760 * H N +
      56.51257543029838322010155815667001423636529906254240 * (H N / Real.log N) +
      3.169811299999 * R70A12.markedErr N - 404.54593981000418 * totalErr N ≤
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [net70 hn he, R70A12.root_complement hn he, R70A12.singles_marked hn he,
    R74TriplePooled.all_mass hn he, R74Triple36.triples_mass hn he,
    R71A14.bound_refined hn he, R71A08.base_tight hn he]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.57490678070970113522113923 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [raw hn he, hp, hm, div_nonneg hp.le (Real.log_natCast_nonneg N),
    Band55.small_error hn hb]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.709527360509495166 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb, P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.709527360509495166 ∧ Budget64.rowFee N ≤ 1.709527360509495166 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨pooled hn he hb, (Budget64.exact_rows hn _).mp (pooled hn he hb)⟩

/-- On the target side of the crossover, every certificate using the
second lower bound also works with the first one. The reverse implication
from the actual sifted sum back to either certificate is not used. -/
theorem small_error_iff (hn : threshold ≤ N) {e : ℝ} (he : e ≤ 1.70170644203) :
    (R - 18 * e) * H N ≤ max (bound66 N) (bound70 N) ↔
      (R - 18 * e) * H N ≤ bound66 N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.trans (le_max_left ..)⟩
  rcases le_max_iff.mp h with h | h
  · exact h
  have hp := P13.hpos (above hn)
  have hq : H N / Real.log N ≤ H N / 10^20 :=
    div_le_div_of_nonneg_left hp.le (by positivity) (by linarith only [K15.huge hn])
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hr : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hf : 0 ≤ Quartic70.fourth N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  unfold bound70 R at h
  unfold bound66 R
  linarith only [h, hp, hq, hm, hr, hf, R70A12.marked_le N, mul_le_mul_of_nonneg_right he hp.le]

/-- A sufficient residual on actual first-band triples and their refund. -/
theorem target_of_signed (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : 16.4389292 * Base58.triples N - 5.3207547 * Third58.refund N ≤
      0.14609165834778541295 * H N) : Joint.Pooled N 1.699998 := by
  apply criterion hn he
  apply le_max_of_le_left
  unfold R bound66
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [hp, hm, h, div_nonneg hp.le (Real.log_natCast_nonneg N), Band55.small_error hn hb]

theorem target_of_triples (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (ht : Base58.triples N ≤ 0.008886932753976786 * H N) :
    Joint.Pooled N 1.699998 := by
  have hr : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  apply target_of_signed hn he hb
  linarith only [ht, hr, P13.hpos (above hn)]

/-- Only a necessary condition for these two lower estimates to certify the
target. It does not put an upper bound on the true signed sum. -/
theorem necessary_triples (hn : threshold ≤ N) (he : Even N)
    (h : (R - 18 * 1.699998) * H N ≤ max (bound66 N) (bound70 N)) :
    Base58.triples N < 0.009473653834734328 * H N := by
  have hc := (small_error_iff hn (by norm_num : (1.699998:ℝ) ≤ 1.70170644203)).mp h
  have hp := P13.hpos (above hn)
  have hq : H N / Real.log N ≤ H N / 10^20 :=
    div_le_div_of_nonneg_left hp.le (by positivity) (by linarith only [K15.huge hn])
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have aux (n : ℕ) : (n - 1).choose 3 ≤ n.choose 4 := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one, Nat.choose_succ_succ]
      omega
  have hr : Third58.refund N ≤ Quartic70.fourth N :=
    sum_le_sum fun p _ ↦ Nat.cast_le.mpr (aux (Anchor57.start N p).card)
  unfold bound66 R at hc
  linarith only [hc, hp, hq, hm, R70A12.marked_le N, hr, QuarticEnvelope74.bound hn he]

#print axioms reserve66
#print axioms net66
#print axioms net70
#print axioms joined
#print axioms criterion
#print axioms raw
#print axioms lower
#print axioms pooled
#print axioms eventual
#print axioms small_error_iff
#print axioms target_of_signed
#print axioms target_of_triples
#print axioms necessary_triples
end Article169.TailEnvelope74
