import CommonLedger74

/-! Intersect the common-scale ledger with the 144-cell first-band estimates.
The application to the number-theoretic inputs is in GridApplication74. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
namespace Article169.GridLedger74
open Sift Charge55 MinimalPooledNonImplication74 TripleLedgerCountermodel74 CommonLedger74

structure Grid (h u r s t q e m x a : ℝ) : Prop where
  common : Common h u r s t q e m x a
  scale : x ≤ 12.9023394390240012902339439024 * h
  triples : t ≤ 0.00160891918284432 * x + 3 * e
  tight : t ≤ 0.020758821427014538269406886381453619352474368 * h + 3 * e

theorem grid_witness :
    Grid 1 (1 / 10^240) 0.001 63.6 0.02 0.00195 0 0 12.902339 0.324 ∧
      ¬ targetCoeff * 1 ≤ 63.6 := by
  exact ⟨⟨common_witness.1, by norm_num, by norm_num, by norm_num⟩, common_witness.2⟩

theorem grid_nonimplication :
    ¬ ∀ h u r s t q e m x a : ℝ, Grid h u r s t q e m x a → targetCoeff * h ≤ s := by
  intro f
  exact grid_witness.2 (f _ _ _ _ _ _ _ _ _ _ grid_witness.1)

def gridBest : ℝ := optimum + 11.840306 *
  (0.001608923366003996712 - 0.00160891918284432) * 12.9023389317

def remaining (t e x a : ℝ) : ℝ :=
  11.840306 * (0.00160891918284432 * x + 3 * e - t) +
  5.221366 * (0.025164090197377 * x + 3 * e - a)

theorem grid_lower {h u r s t q e m x a : ℝ} (z : Grid h u r s t q e m x a) :
    gridBest * h + remaining t e x a ≤ s := by
  have hs := z.common.signed
  unfold gain at hs
  unfold gridBest remaining
  linarith only [hs, base_lower z.common, z.common.prev.x_lower, z.common.prev.raw.2.1]

theorem approach_grid {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 10^240) :
    let e : ℝ := 1 / 10^139
    let x : ℝ := 12.9023389317 * (1 + 0.999999999999 * u)
    let q : ℝ := 0.00195622544422095942709933 + 3.9 * e
    Grid 1 u (4 / 11 * q) (gridBest + 57 * u) (0.00160891918284432 * x + 3 * e)
      q e 0 x (0.025164090197377 * x + 3 * e) := by
  dsimp only
  unfold gridBest optimum
  refine ⟨⟨⟨⟨by norm_num, hu, hu', by norm_num, le_rfl, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_⟩, le_rfl, by norm_num, le_rfl, ?_, ?_, ?_,
    ?_, le_rfl, ?_, ?_, ?_⟩, le_rfl, by norm_num, ?_⟩, ?_, le_rfl, ?_⟩
  all_goals try unfold net
  all_goals try unfold base gain
  all_goals linarith only [hu, hu']

theorem grid_iff (c : ℝ) :
    (∀ h u r s t q e m x a : ℝ, Grid h u r s t q e m x a → c * h ≤ s) ↔
      c ≤ gridBest := by
  constructor
  · intro f
    by_contra! hc
    let u := min ((c - gridBest) / 100) (1 / 10^240)
    have hu : 0 < u := lt_min (by linarith only [hc]) (by norm_num)
    have hs := f _ _ _ _ _ _ _ _ _ _ (approach_grid hu (min_le_right _ _))
    have hl : u ≤ (c - gridBest) / 100 := min_le_left _ _
    linarith only [hc, hs, hl]
  · intro hc h u r s t q e m x a z
    have hg : 0 ≤ remaining t e x a := by
      unfold remaining
      linarith only [z.triples, z.common.prev.all_mass]
    exact (mul_le_mul_of_nonneg_right hc z.common.prev.raw.1.le).trans
      ((le_add_of_nonneg_right hg).trans (grid_lower z))

def gridEr := (R - gridBest) / 18

theorem grid_bounds :
    1.70989530566358836924 < gridEr ∧ gridEr < 1.70989530566358836925 ∧
    0.17815150194459064643 < targetCoeff - gridBest ∧
    targetCoeff - gridBest < 0.17815150194459064644 := by
  norm_num [gridEr, gridBest, targetCoeff, R, optimum]

#print axioms grid_witness
#print axioms grid_nonimplication
#print axioms grid_lower
#print axioms approach_grid
#print axioms grid_iff
#print axioms grid_bounds
end Article169.GridLedger74
