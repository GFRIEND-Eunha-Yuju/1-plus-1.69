import TripleReserve74
import R74CommonScale

/-!
R74 Linear at 4fa4cc8. Restore the two moment savings in the signed estimate.
Optimality refers only to the displayed real inequalities.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.CommonLedger74
open Finset Filter Sift Charge55 Duo55 MinimalPooledNonImplication74
open TripleLedgerCountermodel74
variable {N : ℕ}

def gain (t e x a : ℝ) : ℝ :=
  11.840306 * (0.001608923366003996712 * x + 3 * e - t) +
  5.221366 * (0.025164090197377 * x + 3 * e - a)

def base (h u r q e m x : ℝ) : ℝ :=
  7.296846177156140977267918 * h + 0.21215630869160560830 * u +
  4.363582403136032634567059480 * x + 5.3207547 * r + 3.169811299999 * m -
  16.7501726 * q - 359.97121000000418 * e

/-- Strengthen R74CommonScale.combined by retaining both unused margins. -/
theorem with_gain (hn : threshold ≤ N) (he : Even N) :
    base (H N) (H N / Real.log N) (Third58.refund N) (Quartic70.fourth N)
      (totalErr N) (R70A12.markedErr N) (mass N) + TripleReserve74.savings N ≤
        sumAP N (small N ordinary) (Joint.combined N) := by
  have anchor :
      0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
        3 * totalErr N ≤
        ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    R70A08.price00 hn he
  rw [← BP16.ledger hn, R64A01.price hn]
  unfold base TripleReserve74.savings mass allTriples
  linarith only [Tail70.moments hn, Rows70.reserved hn he, anchor,
    R66A08.pair01 hn he, R66A08.pair02 hn he, Rect64.pair11 hn he,
    Rect64.pair12 hn he, Rect64.pair22 hn he, R74TailSieve.mixed hn he,
    R70A12.root_complement hn he, R70A12.singles_marked hn he]

structure Common (h u r s t q e m x a : ℝ) : Prop where
  prev : Combined h u r s t q e m x a
  refund_floor : 4 / 11 * q ≤ r
  fourth : q ≤ 0.00195622544422095942709933 * h + 3.9 * e
  signed : base h u r q e m x + gain t e x a ≤ s

theorem realized (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Common (H N) (H N / Real.log N) (Third58.refund N)
      (sumAP N (small N ordinary) (Joint.combined N)) (Base58.triples N)
      (Quartic70.fourth N) (totalErr N) (R70A12.markedErr N) (mass N) (allTriples N) := by
  refine ⟨combined_realized hn he hb, ?_, R74CommonScale.fourth hn he, with_gain hn he⟩
  simpa only [R64A01.moment, Quartic70.fourth, Nat.cast_sum] using
    (le_max_left _ _).trans (R64A01.refund_floor hn)

theorem common_witness :
    Common 1 (1 / 10^240) 0.001 63.6 0.02 0.00195 0 0 12.902339 0.324 ∧
      ¬ targetCoeff * 1 ≤ 63.6 := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, witness.2⟩
  all_goals norm_num [RawPooledInterface74.Raw, net, base, gain]

theorem common_nonimplication :
    ¬ ∀ h u r s t q e m x a : ℝ, Common h u r s t q e m x a → targetCoeff * h ≤ s := by
  intro f
  exact common_witness.2 (f _ _ _ _ _ _ _ _ _ _ common_witness.1)

def optimum : ℝ :=
  7.296846177156140977267918 + 4.363582403136032634567059480 * 12.9023389317 -
  (16.7501726 - 5.3207547 * (4 / 11)) * (0.00195622544422095942709933 + 3.9 / 10^139) -
  359.97121000000418 / 10^139

theorem base_lower {h u r s t q e m x a : ℝ} (z : Common h u r s t q e m x a) :
    optimum * h ≤ base h u r q e m x := by
  obtain ⟨_, hu, _, _, he, _⟩ := z.prev.raw
  unfold optimum base
  linarith only [hu, he, z.prev.x_lower, z.prev.marked_nonneg, z.refund_floor, z.fourth]

theorem approach_common {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 10^240) :
    let e : ℝ := 1 / 10^139
    let x : ℝ := 12.9023389317 * (1 + 0.999999999999 * u)
    let q : ℝ := 0.00195622544422095942709933 + 3.9 * e
    Common 1 u (4 / 11 * q) (optimum + 57 * u) (0.001608923366003996712 * x + 3 * e)
      q e 0 x (0.025164090197377 * x + 3 * e) := by
  dsimp only
  unfold optimum
  refine ⟨⟨⟨by norm_num, hu, hu', by norm_num, le_rfl, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_⟩, le_rfl, by norm_num, le_rfl, ?_, le_rfl, ?_,
    ?_, le_rfl, ?_, ?_, ?_⟩, le_rfl, by norm_num, ?_⟩
  all_goals try unfold net
  all_goals try unfold base gain
  all_goals linarith only [hu, hu']

theorem common_iff (c : ℝ) :
    (∀ h u r s t q e m x a : ℝ, Common h u r s t q e m x a → c * h ≤ s) ↔
      c ≤ optimum := by
  constructor
  · intro f
    by_contra! hc
    let u := min ((c - optimum) / 100) (1 / 10^240)
    have hu : 0 < u := lt_min (by linarith only [hc]) (by norm_num)
    have hs := f _ _ _ _ _ _ _ _ _ _ (approach_common hu (min_le_right _ _))
    have hl : u ≤ (c - optimum) / 100 := min_le_left _ _
    linarith only [hc, hs, hl]
  · intro hc h u r s t q e m x a z
    have hg : 0 ≤ gain t e x a := by
      unfold gain
      linarith only [z.prev.first_mass, z.prev.all_mass]
    exact ((mul_le_mul_of_nonneg_right hc z.prev.raw.1.le).trans
      (base_lower z)).trans ((le_add_of_nonneg_right hg).trans z.signed)

def limitEr := (R - optimum) / 18

theorem limit_bounds : 1.70989534116644592580 < limitEr ∧ limitEr < 1.70989534116644592581 := by
  norm_num [limitEr, R, optimum]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N limitEr := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hc : R - 18 * limitEr ≤ optimum := by unfold limitEr; linarith only
  exact (common_iff _).mpr hc _ _ _ _ _ _ _ _ _ _ (realized hn he hb)

/-- Even the largest possible base leaves this much to be obtained from
moment savings and/or additional slack in the signed estimate. -/
theorem necessary_gain (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (ht : Joint.Pooled N 1.699998) :
    0.14916775725501559625 * H N <
      sumAP N (small N ordinary) (Joint.combined N) -
        base (H N) (H N / Real.log N) (Third58.refund N) (Quartic70.fourth N)
          (totalErr N) (R70A12.markedErr N) (mass N) := by
  have z := realized hn he hb
  have hs := (pooled_iff_sum N).mp ht
  unfold targetCoeff R at hs
  obtain ⟨hh, _, hu, he0, _, hr, hq, _⟩ := z.prev.raw
  unfold base
  linarith only [hs, z.prev.x_upper, z.prev.marked_le, hh, hu, he0, hr, hq]

theorem pooled_of_savings (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hg : 0.17815214099602666450 * H N ≤ TripleReserve74.savings N) :
    Joint.Pooled N 1.699998 := by
  apply (pooled_iff_sum N).mpr
  have h : targetCoeff - optimum ≤ 0.17815214099602666450 := by
    norm_num [targetCoeff, R, optimum]
  linarith only [mul_le_mul_of_nonneg_right h (P13.hpos (above hn)).le, hg,
    with_gain hn he, base_lower (realized hn he hb)]

#print axioms with_gain
#print axioms realized
#print axioms common_witness
#print axioms common_nonimplication
#print axioms base_lower
#print axioms approach_common
#print axioms common_iff
#print axioms limit_bounds
#print axioms eventual
#print axioms necessary_gain
#print axioms pooled_of_savings
end Article169.CommonLedger74
