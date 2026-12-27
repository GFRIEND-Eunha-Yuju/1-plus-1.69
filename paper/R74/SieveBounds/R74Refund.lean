import R74TriplePooled
import R71A13

/-!
# Joint use of the density, triples and fourth-moment refund

The signed sum is bounded before replacing any pure first-band moment.
The coefficient of tri(1,2) in R74TailSieve.mixed is 2.1712685.
The diagnostic ceilings below apply to the specified lower certificates only.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.R74Refund
open Finset Filter Real Sift Charge55
variable {N : ℕ}

private theorem err_nonneg (N : ℕ) : 0 ≤ totalErr N :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem ratio_bounds (hn : threshold ≤ N) :
    0 ≤ H N / Real.log N ∧ H N / Real.log N ≤ H N / 10 ^ 240 := by
  have hp := (P13.hpos (above hn)).le
  exact ⟨div_nonneg hp (by linarith only [K15.huge hn]),
    div_le_div_of_nonneg_left hp (by positivity) (K15.huge hn)⟩

/-- The two directions have different uses. The upper one is diagnostic only. -/
theorem refund_bounds (hn : threshold ≤ N) :
    (4 / 11 : ℝ) * Quartic70.fourth N ≤ Third58.refund N ∧
    Third58.refund N ≤ Quartic70.fourth N := by
  constructor
  · simpa only [R64A01.moment, Quartic70.fourth, Nat.cast_sum] using
      (le_max_left _ _).trans (R64A01.refund_floor hn)
  · unfold Third58.refund Quartic70.fourth
    refine sum_le_sum fun p _ ↦ ?_
    apply Nat.cast_le.mpr
    cases (Anchor57.start N p).card with
    | zero => decide
    | succ k =>
      rw [Nat.succ_sub_one, Nat.choose_succ_succ]
      omega


def mass (N : ℕ) := T09.X N * Q11.density (small N ordinary)

/-- Preserve the common density in the anchor, the ordinary root, the
singleton estimate and the bound for all triples. Keep the fourth moment. -/
theorem net (hn : threshold ≤ N) (he : Even N) :
    7.296846177156140977267918 * H N +
      0.2121563086916056083 * (H N / Real.log N) +
      0.192567911245587509842133352 * mass N -
      5.2213660 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      6.5195513 * Base58.triples N - 16.7501726 * Quartic70.fourth N -
      290.786194000004 * totalErr N ≤ BP16.refund N - Base58.weighted N := by
  rw [R64A01.price hn]
  have h00 : 0.01651472386280223624 * mass N - 3 * totalErr N ≤
      ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    R70A08.price00 hn he
  linarith only [Tail70.moments hn, Rows70.reserved hn he, h00,
    R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R74TailSieve.mixed hn he]

def raw (h u f e t : ℝ) : ℝ :=
  63.89133247382543 * h + 232.26573920932482 * u + 5.3207547 * f -
    398.3686379201258 * e - 16.4389292 * t

def joint (h u f e t q x m : ℝ) : ℝ :=
  7.296846177156140977267918 * h + 0.2121563086916056083 * u +
    4.382632548120069952860133352 * x - 11.840306 * t -
    16.7501726 * q + 5.3207547 * f + 3.169811299999 * m -
    324.45029200000418 * e

theorem before_triples (hn : threshold ≤ N) (he : Even N) :
    joint (H N) (H N / Real.log N) (Third58.refund N) (totalErr N) (Base58.triples N)
      (Quartic70.fourth N) (mass N) (R70A12.markedErr N) ≤ Budget64.S N := by
  unfold joint Budget64.S
  rw [← BP16.ledger hn]
  have h := net hn he
  unfold mass at h ⊢
  linarith only [h, R70A12.root_complement hn he, R70A12.singles_marked hn he,
    R74TriplePooled.all_mass hn he]

/-- Pay only the net price 16.7501726 - 5.3207547 * 4/11 on the fourth moment. -/
theorem signed_lower (hn : threshold ≤ N) (he : Even N) :
    63.56828312888341643703 * H N + 56.51257543029838322123 * (H N / Real.log N) +
      3.169811299999 * R70A12.markedErr N - 417.751085565459 * totalErr N <
      Budget64.S N := by
  have h := before_triples hn he
  unfold joint mass at h
  linarith only [h, (refund_bounds hn).1, R71A14.bound_refined hn he,
    R74Triple36.triples_mass hn he, R71A08.base_tight hn he,
    P13.hpos (above hn), err_nonneg N, (ratio_bounds hn).1]

theorem sharp (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.56828312888341643702 * H N < Budget64.S N := by
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [signed_lower hn he, P13.hpos (above hn), hm,
    (ratio_bounds hn).1, Band55.small_error hn hb]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.709895341166510983 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  have hs := sharp hn he hb
  unfold Budget64.S at hs
  linarith only [hs, P13.hpos (above hn)]

theorem row_fee (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Budget64.rowFee N ≤ 1.709895341166510983 :=
  (Budget64.exact_rows hn _).mp (pooled hn he hb)

/-- No explicit effective threshold for Prefix54.Uniform is asserted. -/
theorem eventual :
    ∀ᶠ N : ℕ in atTop, Even N →
      63.56828312888341643702 * H N < Budget64.S N ∧
      Joint.Pooled N 1.709895341166510983 ∧ Budget64.rowFee N ≤ 1.709895341166510983 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨sharp hn he hb, pooled hn he hb, row_fee hn he hb⟩

theorem exact_gap :
    0.17815214099719767847 < (R - 18 * 1.699998) - 63.56828312888341643702 ∧
    (R - 18 * 1.699998) - 63.56828312888341643702 < 0.17815214099719767849 := by
  norm_num [R]

end Article169.R74Refund

