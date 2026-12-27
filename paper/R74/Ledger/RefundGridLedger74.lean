import GridApplication74
import RefundTailPooled74

/-! Ledger audit for the 144-cell first-band certificate together with
the split refund. The refund is spent exactly once in RefundTail74.moments.
No upper bound for the actual prime sum is claimed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.RefundGridLedger74
open Finset Filter Sift Charge55 Duo55 MinimalPooledNonImplication74
open TripleLedgerCountermodel74 CommonLedger74 GridLedger74
variable {N : ℕ}

def price (h u q e m x : ℝ) : ℝ :=
  7.296846177156140977267918 * h + 0.21215630869160560830 * u +
  4.3635824526659232536982133520 * x + 3.169811299999 * m -
  11.4294179 * q - 359.97121000000418 * e

theorem with_remaining (hn : threshold ≤ N) (he : Even N) :
    price (H N) (H N / Real.log N) (Quartic70.fourth N)
      (totalErr N) (R70A12.markedErr N) (mass N) +
    remaining (Base58.triples N) (totalErr N) (mass N) (allTriples N) ≤
      sumAP N (small N ordinary) (Joint.combined N) := by
  have anchor :
      0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
        3 * totalErr N ≤
        ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    R70A08.price00 hn he
  rw [← BP16.ledger hn, R64A01.price hn]
  unfold price remaining mass allTriples
  linarith only [RefundTail74.moments hn, Rows70.reserved hn he, anchor,
    R66A08.pair01 hn he, R66A08.pair02 hn he, Rect64.pair11 hn he,
    Rect64.pair12 hn he, Rect64.pair22 hn he, R74TailSieve.mixed hn he,
    R70A12.root_complement hn he, R70A12.singles_marked hn he]

structure JointLedger (h u r s t q e m x a : ℝ) : Prop where
  grid : Grid h u r s t q e m x a
  tail : 9.75906411730671707 * h + 2.69673276694921499878 * u +
    4.321455561852 * x - 5.221366 * a - 11.840306 * t +
    3.169811299999 * m - 354.00000000000018 * e ≤ s
  joint : price h u q e m x + remaining t e x a ≤ s

theorem realized (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    JointLedger (H N) (H N / Real.log N) (Third58.refund N)
      (sumAP N (small N ordinary) (Joint.combined N)) (Base58.triples N)
      (Quartic70.fourth N) (totalErr N) (R70A12.markedErr N) (mass N) (allTriples N) := by
  refine ⟨GridApplication74.realized hn he hb, ?_, with_remaining hn he⟩
  rw [← BP16.ledger hn]
  unfold mass allTriples
  linarith only [RefundTailPooled74.joint_tail hn he, R70A12.root_complement hn he,
    R70A12.singles_marked hn he]

theorem joint_witness :
    JointLedger 1 (1 / 10^240) 0.001 63.6 0.02 0.00195 0 0 12.902339 0.324 ∧
      ¬ targetCoeff * 1 ≤ 63.6 := by
  exact ⟨⟨grid_witness.1, by norm_num, by norm_num [price, remaining]⟩, grid_witness.2⟩

theorem joint_nonimplication :
    ¬ ∀ h u r s t q e m x a : ℝ, JointLedger h u r s t q e m x a → targetCoeff * h ≤ s := by
  intro f
  exact joint_witness.2 (f _ _ _ _ _ _ _ _ _ _ joint_witness.1)

def sharp : ℝ :=
  63.5749074197620405421514493068623490584 -
  (359.97121000000418 + 11.4294179 * 3.9) / 10^139

theorem sharp_lower {h u r s t q e m x a : ℝ} (z : JointLedger h u r s t q e m x a) :
    sharp * h + remaining t e x a ≤ s := by
  obtain ⟨_, hu, _, _, he, _⟩ := z.grid.common.prev.raw
  refine (add_le_add ?_ le_rfl).trans z.joint
  unfold price sharp
  linarith only [hu, he, z.grid.common.prev.x_lower, z.grid.common.prev.marked_nonneg,
    z.grid.common.fourth]

theorem approach_joint {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 10^240) :
    let e : ℝ := 1 / 10^139
    let x : ℝ := 12.9023389317 * (1 + 0.999999999999 * u)
    let q : ℝ := 0.00195622544422095942709933 + 3.9 * e
    JointLedger 1 u (4 / 11 * q) (sharp + 57 * u) (0.00160891918284432 * x + 3 * e)
      q e 0 x (0.025164090197377 * x + 3 * e) := by
  dsimp only
  unfold sharp
  refine ⟨⟨⟨⟨⟨by norm_num, hu, hu', by norm_num, le_rfl, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_⟩, le_rfl, by norm_num, le_rfl, ?_, ?_, ?_,
    ?_, le_rfl, ?_, ?_, ?_⟩, le_rfl, by norm_num, ?_⟩, ?_, le_rfl, ?_⟩, ?_, ?_⟩
  all_goals try unfold net
  all_goals try unfold base gain
  all_goals try unfold price remaining
  all_goals linarith only [hu, hu']

theorem sharp_iff (c : ℝ) :
    (∀ h u r s t q e m x a : ℝ, JointLedger h u r s t q e m x a → c * h ≤ s) ↔
      c ≤ sharp := by
  constructor
  · intro f
    by_contra! hc
    let u := min ((c - sharp) / 100) (1 / 10^240)
    have hu : 0 < u := lt_min (by linarith only [hc]) (by norm_num)
    have hs := f _ _ _ _ _ _ _ _ _ _ (approach_joint hu (min_le_right _ _))
    have hl : u ≤ (c - sharp) / 100 := min_le_left _ _
    linarith only [hc, hs, hl]
  · intro hc h u r s t q e m x a z
    have hg : 0 ≤ remaining t e x a := by
      unfold remaining
      linarith only [z.grid.triples, z.grid.common.prev.all_mass]
    exact (mul_le_mul_of_nonneg_right hc z.grid.common.prev.raw.1.le).trans
      ((le_add_of_nonneg_right hg).trans (sharp_lower z))

def sharpEr := (R - sharp) / 18

theorem bounds :
    1.70952732500658742074 < sharpEr ∧ sharpEr < 1.70952732500658742075 ∧
    0.17152785011857357334 < targetCoeff - sharp ∧
    targetCoeff - sharp < 0.17152785011857357335 := by
  norm_num [sharpEr, sharp, targetCoeff, R]

theorem eventual_pooled : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N sharpEr ∧ Budget64.rowFee N ≤ sharpEr := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  have hp : Joint.Pooled N sharpEr := by
    refine ⟨(small N ordinary).card, ?_⟩
    rw [Joint.full_lower]
    have hc : R - 18 * sharpEr ≤ sharp := by unfold sharpEr; linarith only
    exact (sharp_iff _).mpr hc _ _ _ _ _ _ _ _ _ _ (realized hn he hb)
  exact ⟨hp, (Budget64.exact_rows hn _).mp hp⟩

theorem necessary (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (ht : Joint.Pooled N 1.699998) :
    0.14916711825984924178 * H N <
      sumAP N (small N ordinary) (Joint.combined N) -
        price (H N) (H N / Real.log N) (Quartic70.fourth N)
          (totalErr N) (R70A12.markedErr N) (mass N) := by
  have z := (realized hn he hb).grid
  have hs := (pooled_iff_sum N).mp ht
  unfold targetCoeff R at hs
  obtain ⟨hh, _, hu, he0, _, hr, hq, _⟩ := z.common.prev.raw
  unfold price
  linarith only [hs, z.scale, z.common.prev.marked_le, hh, hu, he0, hr, hq]

theorem pooled_of_remaining (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hg : 0.17152785011857357335 * H N ≤
      remaining (Base58.triples N) (totalErr N) (mass N) (allTriples N)) :
    Joint.Pooled N 1.699998 := by
  apply (pooled_iff_sum N).mpr
  linarith only [mul_le_mul_of_nonneg_right bounds.2.2.2.le (P13.hpos (above hn)).le,
    hg, sharp_lower (realized hn he hb)]

#print axioms with_remaining
#print axioms realized
#print axioms joint_witness
#print axioms joint_nonimplication
#print axioms sharp_lower
#print axioms approach_joint
#print axioms sharp_iff
#print axioms bounds
#print axioms eventual_pooled
#print axioms necessary
#print axioms pooled_of_remaining
end Article169.RefundGridLedger74
