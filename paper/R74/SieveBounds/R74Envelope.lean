import R74LinearScope
import R74JointInput
import R74CommonScale
import Triples74

/-!
# The exact uniform coefficient of the projected sieve inequalities

The additional input is the joint refund inequality proved in R74JointInput.
The use of q instead of f in the new lower certificate is justified by that
inequality and does not assert that the two actual moments coincide.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.R74Refund
open Finset Filter Real Sift Charge55
variable {N : ℕ} {h u f e t q x m s c : ℝ}

private theorem moment_net (hn : threshold ≤ N) (he : Even N) :
    7.296846177156140977267918 * H N +
      0.2121563086916056083 * (H N / Real.log N) +
      0.192567911245587509842133352 * mass N -
      5.2213660 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      6.5195513 * Base58.triples N - 11.4294179 * Quartic70.fourth N -
      290.786194000004 * totalErr N ≤
        BP16.refund N + 5.3207547 * Third58.refund N - Base58.weighted N := by
  rw [R64A01.price hn]
  have h00 : 0.01651472386280223624 * mass N - 3 * totalErr N ≤
      ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    R70A08.price00 hn he
  linarith only [R74JointInput.moments hn, Rows70.reserved hn he, h00,
    R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R74TailSieve.mixed hn he]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    joint (H N) (H N / Real.log N) (Quartic70.fourth N) (totalErr N) (Base58.triples N)
      (Quartic70.fourth N) (mass N) (R70A12.markedErr N) ≤ Budget64.S N := by
  unfold joint Budget64.S
  rw [← BP16.ledger hn]
  have h := moment_net hn he
  unfold mass at h ⊢
  linarith only [h, R70A12.root_complement hn he, R70A12.singles_marked hn he,
    R74TriplePooled.all_mass hn he]

def highIntercept (h u f e t : ℝ) : ℝ :=
  63.8925268484614555 * h + 232.190749692 * u + 5.3207547 * f -
    16.4389292 * t - 419 * e

def lowSlope (h u e t q : ℝ) : ℝ :=
  63.84305664619988 * h + 232.190749692 * u -
    (11.840306 * t + 11.4294179 * q + 419 * e)

structure System (h u f e t q x m s : ℝ) : Prop extends Inputs h u f e t q x m s where
  grid : t ≤ 0.00160891918284432 * x + 3 * e
  scale : x ≤ 12.9023394390240012902339439024 * h
  refined : q ≤ 0.00195622544422095942709933 * h + 3.9 * e
  first : highIntercept h u f e t < s
  second : lowSlope h u e t q < s
  combined : joint h u q e t q x m ≤ s

private theorem high_bound (hn : threshold ≤ N) (he : Even N) :
    highIntercept (H N) (H N / Real.log N) (Third58.refund N)
      (totalErr N) (Base58.triples N) < Budget64.S N := by
  have hr : 0.241229214935212043454 * H N - 7 * totalErr N ≤ Tail66.reserve N := by
    unfold Tail66.reserve
    linarith only [R70A07.explicit_lower hn he, R70A06.explicit_lower hn he,
      R70A05.explicit_lower hn he, Band55.total_nonneg N]
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold Budget64.S highIntercept
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Tail66.moments hn, hr, R71A08.anchor_full_tight hn he,
    R66A08.pair01 hn he, R66A08.pair02 hn he, Rect64.pair11 hn he,
    Rect64.pair12 hn he, Rect64.pair22 hn he, R71A11.explicit_all_refined hn he,
    R70A16.priced hn he, P13.hpos (above hn), Band55.total_nonneg N, hm,
    R70A12.root_singles hn he, div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

private theorem low_bound (hn : threshold ≤ N) (he : Even N) :
    lowSlope (H N) (H N / Real.log N) (totalErr N)
      (Base58.triples N) (Quartic70.fourth N) < Budget64.S N := by
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold Budget64.S lowSlope
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [R74JointInput.moments hn, Rows70.reserved hn he,
    R71A08.anchor_full_tight hn he, R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R71A11.explicit_all_refined hn he, R74TailSieve.mixed hn he,
    P13.hpos (above hn), Band55.total_nonneg N, hm,
    R70A12.root_singles hn he, div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem realized_system (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    System (H N) (H N / Real.log N) (Third58.refund N) (totalErr N)
      (Base58.triples N) (Quartic70.fourth N) (mass N) (R70A12.markedErr N) (Budget64.S N) :=
  ⟨realized hn he hb, Triples74.triples_mass hn he, Triples74.scale hn he,
    R74CommonScale.fourth hn he, high_bound hn he, low_bound hn he,
    combined hn he⟩

def best : ℝ := 63.5749074197620405421514493068623490584 - 404.54593981000418 / 10^139
def slope : ℝ := 56.5125760693498192386540796201922412642657576439416

theorem finite (hn : threshold ≤ N) (he : Even N) :
    63.5749074197620405421514493068623490584 * H N + slope * (H N / Real.log N) +
      3.169811299999 * R70A12.markedErr N - 404.54593981000418 * totalErr N ≤ Budget64.S N := by
  have h := combined hn he
  unfold joint mass at h
  unfold slope
  linarith only [h, R74CommonScale.fourth hn he, Triples74.triples_mass hn he,
    R71A08.base_tight hn he]

theorem guarantee (v : System h u f e t q x m s) : best * h + slope * u ≤ s := by
  have hb := v.combined
  unfold joint at hb
  unfold best slope
  linarith only [hb, v.mp, v.ec, v.grid, v.xl, v.refined]

theorem sharp_pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.709527325006587421 := by
  have v := realized_system hn he hb
  have hs := guarantee v
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  unfold best slope Budget64.S at hs
  linarith only [hs, v.hp, v.up]

theorem eventual_sharp :
    ∀ᶠ N : ℕ in atTop, Even N →
      63.57490741976204054215 * H N < Budget64.S N ∧
      Joint.Pooled N 1.709527325006587421 ∧ Budget64.rowFee N ≤ 1.709527325006587421 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  have hp := sharp_pooled hn he hb
  refine ⟨?_, hp, (Budget64.exact_rows hn _).mp hp⟩
  have v := realized_system hn he hb
  have hs := guarantee v
  unfold best slope at hs
  linarith only [hs, v.hp, v.up]

/-- Extreme scalar family, with e and the two charged moments at their caps. -/
theorem boundary (hu : 0 < u) (hc : u ≤ 1 / 10^240) :
    ∃ f e t q x m : ℝ, System 1 u f e t q x m (best + slope * u) := by
  let e : ℝ := 1 / 10^139
  let x : ℝ := 12.9023389317 * (1 + 0.999999999999 * u)
  let t : ℝ := 0.00160891918284432 * x + 3 * e
  let q : ℝ := 0.00195622544422095942709933 + 3.9 * e
  refine ⟨q, e, t, q, x, 0, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · constructor <;> (try dsimp only [raw, joint, best, slope, t, q, e, x]) <;>
      linarith only [hu,hc]
  all_goals
    dsimp only [highIntercept, lowSlope, joint, best, slope, t, q, e, x]
    linarith only [hu,hc]

/-- Optimality is specific to System. There is no upper bound on the actual sum here. -/
theorem optimal_iff :
    (∀ h u f e t q x m s : ℝ, System h u f e t q x m s → c * h ≤ s) ↔ c ≤ best := by
  have hb : 0 < slope := by norm_num [slope]
  constructor
  · intro hall
    by_contra! h
    let z := min (1 / 10^240 : ℝ) ((c - best) / (2 * slope))
    have hpos : 0 < z := lt_min (by positivity)
      (div_pos (sub_pos.mpr h) (by positivity))
    have hle : z ≤ (c - best) / (2 * slope) := min_le_right _ _
    obtain ⟨f, e, t, q, x, m, v⟩ := boundary hpos (min_le_left _ _)
    linarith only [hall _ _ _ _ _ _ _ _ _ v, (le_div_iff₀ (by positivity)).mp hle,h]
  · intro hc h u f e t q x m s v
    exact (mul_le_mul_of_nonneg_right hc v.hp.le).trans
      ((le_add_of_nonneg_right (mul_pos hb v.up).le).trans (guarantee v))

theorem strict_gap :
    63.746435 < R - 18 * 1.699998 ∧
    0.17152785011857357334 < (R - 18 * 1.699998) - best ∧
    (R - 18 * 1.699998) - best < 0.17152785011857357335 := by
  norm_num [R,best]

theorem cannot_reach :
    ¬ (∀ h u f e t q x m s : ℝ, System h u f e t q x m s → 63.746435 * h ≤ s) := by
  rw [optimal_iff]
  norm_num [best]

end Article169.R74Refund

