import RefundGridLedger74
import R74MarkedGrid

/-! A uniform obstruction even if the fourth-moment upper coefficient
falls to zero. This statement is about a family of scalar interfaces. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
namespace Article169.MarkedLedger74
open Finset Filter Sift Charge55 Duo55 MinimalPooledNonImplication74
open TripleLedgerCountermodel74 CommonLedger74 GridLedger74 RefundGridLedger74
variable {N : ℕ}

def cap : ℝ := 0.001812725960232

/-- b is the coefficient of H in the fourth-moment upper bound.
d counts the points with exactly three first-band hits. -/
structure Marked (b h u r s t q e m x a d : ℝ) : Prop where
  prev : JointLedger h u r s t q e m x a
  fourth : q ≤ b * h + 3.9 * e
  nonneg : 0 ≤ d
  exact_lo : t ≤ d + 4 * r
  exact_hi : 11 * r + 8 * d ≤ 8 * t
  net_marked : 9.7607042328785646352574626 * h + 2.69673276694921499878 * u +
    4.321455561852 * x - 5.221366 * a - 11.840306 * t +
    3.169811299999 * m - 353.36092381000418 * e ≤ s

theorem marked_realized (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Marked cap (H N) (H N / Real.log N) (Third58.refund N)
      (sumAP N (small N ordinary) (Joint.combined N)) (Base58.triples N)
      (Quartic70.fourth N) (totalErr N) (R70A12.markedErr N) (mass N) (allTriples N)
      (R74RefundCredit.exactThree N) := by
  refine ⟨RefundGridLedger74.realized hn he hb, R74Quartic.bound hn he, ?_,
    (R74RefundCredit.bounds hn).1, (R74RefundCredit.bounds hn).2.1, ?_⟩
  · exact sum_nonneg fun _ _ ↦ ite_nonneg zero_le_one le_rfl
  · rw [← BP16.ledger hn]
    unfold mass allTriples
    linarith only [R74RefundPooled.net hn he, R70A12.root_complement hn he,
      R70A12.singles_marked hn he]

theorem marked_witness {b : ℝ} (hb : 0 ≤ b) :
    Marked b 1 (1 / 10^240) 0 63.7 0.02 0 0 0 12.902339 0.324 0.02 ∧
      ¬ targetCoeff * 1 ≤ 63.7 := by
  refine ⟨⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩, ?_, ?_⟩, by simpa only [mul_one, mul_zero, add_zero] using hb, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals norm_num [RawPooledInterface74.Raw, net, base, gain, price, remaining, targetCoeff, R]

theorem nonimplication {b : ℝ} (hb : 0 ≤ b) :
    ¬ ∀ h u r s t q e m x a d : ℝ, Marked b h u r s t q e m x a d → targetCoeff * h ≤ s := by
  intro f
  exact (marked_witness hb).2 (f _ _ _ _ _ _ _ _ _ _ _ (marked_witness hb).1)

def bestAt (b : ℝ) : ℝ :=
  7.296846177156140977267918 + 4.3635824526659232536982133520 * 12.9023389317 -
    11.4294179 * b - 404.54593981000418 / 10^139

theorem marked_lower {b h u r s t q e m x a d : ℝ} (z : Marked b h u r s t q e m x a d) :
    bestAt b * h + remaining t e x a ≤ s := by
  obtain ⟨_, hu, _, _, he, _⟩ := z.prev.grid.common.prev.raw
  refine (add_le_add ?_ le_rfl).trans z.prev.joint
  unfold price bestAt
  linarith only [hu, he, z.prev.grid.common.prev.x_lower,
    z.prev.grid.common.prev.marked_nonneg, z.fourth]

theorem approach_marked {b u : ℝ} (hb : 0 ≤ b) (hb' : b ≤ cap) (hu : 0 < u) (hu' : u ≤ 1 / 10^240) :
    let e : ℝ := 1 / 10^139
    let x : ℝ := 12.9023389317 * (1 + 0.999999999999 * u)
    let q : ℝ := b + 3.9 * e
    Marked b 1 u (4 / 11 * q) (bestAt b + 57 * u) (0.00160891918284432 * x + 3 * e)
      q e 0 x (0.025164090197377 * x + 3 * e)
      (0.00160891918284432 * x + 3 * e - q / 2) := by
  dsimp only
  unfold bestAt
  unfold cap at hb'
  refine ⟨⟨⟨⟨⟨⟨by norm_num, hu, hu', by norm_num, le_rfl, ?_, ?_,
    ?_, ?_, ?_, ?_⟩, le_rfl, by norm_num, le_rfl, ?_, ?_, ?_,
    ?_, le_rfl, ?_, ?_, ?_⟩, le_rfl, ?_, ?_⟩, ?_, le_rfl, ?_⟩, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals try unfold net
  all_goals try unfold base gain
  all_goals try unfold price remaining
  all_goals linarith only [hu, hu', hb, hb']

theorem optimal_iff_cap {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ cap) (c : ℝ) :
    (∀ h u r s t q e m x a d : ℝ, Marked b h u r s t q e m x a d → c * h ≤ s) ↔
      c ≤ bestAt b := by
  constructor
  · intro f
    by_contra! hc
    let u := min ((c - bestAt b) / 100) (1 / 10^240)
    have hu : 0 < u := lt_min (by linarith only [hc]) (by norm_num)
    have hs := f _ _ _ _ _ _ _ _ _ _ _ (approach_marked hb hb' hu (min_le_right _ _))
    have hl : u ≤ (c - bestAt b) / 100 := min_le_left _ _
    linarith only [hc, hs, hl]
  · intro hc h u r s t q e m x a d z
    have hg : 0 ≤ remaining t e x a := by
      unfold remaining
      linarith only [z.prev.grid.triples, z.prev.grid.common.prev.all_mass]
    exact (mul_le_mul_of_nonneg_right hc z.prev.grid.common.prev.raw.1.le).trans
      ((le_add_of_nonneg_right hg).trans (marked_lower z))

def er := (R - bestAt cap) / 18

theorem bounds_marked :
    1.70943620747486829983 < er ∧ er < 1.70943620747486829984 ∧
    0.16988773454762939706 < targetCoeff - bestAt cap ∧
    targetCoeff - bestAt cap < 0.16988773454762939707 ∧
    0.149169 < targetCoeff - bestAt 0 := by
  norm_num [er, bestAt, cap, targetCoeff, R]

theorem eventual_marked : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N er ∧ Budget64.rowFee N ≤ er := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  have hp : Joint.Pooled N er := by
    refine ⟨(small N ordinary).card, ?_⟩
    rw [Joint.full_lower]
    have hc : R - 18 * er ≤ bestAt cap := by unfold er; linarith only
    exact (optimal_iff_cap (by norm_num [cap] : 0 ≤ cap) le_rfl _).mpr hc
      _ _ _ _ _ _ _ _ _ _ _ (marked_realized hn he hb)
  exact ⟨hp, (Budget64.exact_rows hn _).mp hp⟩

theorem pooled_of_remaining_marked (hn : threshold ≤ N) (he : Even N)
    (hb : Prefix54.Uniform N)
    (hg : 0.16988773454762939707 * H N ≤
      remaining (Base58.triples N) (totalErr N) (mass N) (allTriples N)) :
    Joint.Pooled N 1.699998 := by
  apply (pooled_iff_sum N).mpr
  linarith only [mul_le_mul_of_nonneg_right bounds_marked.2.2.2.1.le (P13.hpos (above hn)).le,
    hg, marked_lower (marked_realized hn he hb)]

#print axioms marked_realized
#print axioms marked_witness
#print axioms nonimplication
#print axioms marked_lower
#print axioms approach_marked
#print axioms optimal_iff_cap
#print axioms bounds_marked
#print axioms eventual_marked
#print axioms pooled_of_remaining_marked
end Article169.MarkedLedger74
