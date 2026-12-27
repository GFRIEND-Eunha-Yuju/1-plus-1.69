import R74JointScale
import Triples74

/-!
Price both third-moment improvements in the same ordinary density units.
Only their weighted sum needs to be nonnegative. The 144-cell instance uses
the independently certified Triples74.triples_mass.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Article169.R74LinearPrices
open Finset Filter Real Sift Duo55 Charge55 R74JointScale
variable {N : ℕ}

def allCount (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)

def scale (N : ℕ) : ℝ := T09.X N * Q11.density (small N ordinary)

def saving (a t : ℝ) : ℝ :=
  5.221366 * (0.025164090197377 - a) +
    11.840306 * (0.001608923366003996712 - t)

/-- The prices may move in opposite directions. The aggregate test suffices. -/
theorem gains_of_prices (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    {a t : ℝ} (hp : 0 ≤ saving a t)
    (ha : allCount N ≤ a * scale N + 3 * totalErr N)
    (ht : Base58.triples N ≤ t * scale N + 3 * totalErr N) :
    (12.9023389317 * saving a t) * H N < gains N := by
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hl' := div_pos (P13.hpos (above hn)) hl
  have hx : 12.9023389317 * H N ≤ scale N := by
    unfold scale
    linarith only [R71A08.base_tight hn he, hl']
  have hs := mul_le_mul_of_nonneg_left hx hp
  unfold allCount scale at ha
  unfold scale at ht
  unfold scale saving at hs
  unfold gains saving
  dsimp only
  linarith only [ha, ht, hs, hm, hl', R71A08.base_tight hn he,
    R74CommonScale.fourth hn he, Band55.small_error hn hb]

/-- The unrounded coefficient obtained using the existing 144-cell certificate. -/
def gridFloor : ℝ := floorCoeff + 12.9023389317 * saving 0.025164090197377 0.00160891918284432

theorem grid_identity :
    gridFloor = 63.5749074197620405421514493068623490584 -
      404.54593981000418 / 10^139 := by
  norm_num [gridFloor, floorCoeff, saving]

theorem grid_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    gridFloor * H N < Budget64.S N := by
  have hg := gains_of_prices (a := 0.025164090197377) (t := 0.00160891918284432)
    hn he hb (by norm_num [saving]) (R74TriplePooled.all_mass hn he)
    (Triples74.triples_mass hn he)
  unfold gridFloor Budget64.S
  linarith only [hg, lower hn he]

theorem grid_threshold :
    ∃ n₀ : ℕ, threshold ≤ n₀ ∧ ∀ N : ℕ, n₀ ≤ N → Even N →
      gridFloor * H N < Budget64.S N ∧
      Joint.Pooled N 1.709527325006587420742 ∧
      Budget64.rowFee N ≤ 1.709527325006587420742 := by
  obtain ⟨n, hu⟩ := eventually_atTop.1 Prefix54.eventual
  refine ⟨max n threshold, le_max_right _ _, ?_⟩
  intro N h he
  have hn : threshold ≤ N := (le_max_right _ _).trans h
  have hsum := grid_lower hn he (hu N ((le_max_left _ _).trans h))
  have hpool : Joint.Pooled N 1.709527325006587420742 := by
    refine ⟨(small N ordinary).card, ?_⟩
    rw [Joint.full_lower]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (P13.hpos (above hn)).le) hsum.le
    rw [grid_identity]
    norm_num [R]
  exact ⟨hsum, hpool, (Budget64.exact_rows hn _).mp hpool⟩

/-- Only the all-triples price below is new input. It remains open. -/
theorem target_of_all_price (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (ha : allCount N ≤ 0.022617951478106122 * scale N + 3 * totalErr N) :
    Joint.Pooled N 1.699998 := by
  have hg := gains_of_prices (a := 0.022617951478106122) (t := 0.00160891918284432)
    hn he hb (by norm_num [saving]) ha (Triples74.triples_mass hn he)
  exact target_of_gains hn he ((mul_le_mul_of_nonneg_right (by norm_num [saving])
    (P13.hpos (above hn)).le).trans hg.le)

theorem gap :
    0.17152785011857357334 < R - 18 * 1.699998 - gridFloor ∧
    R - 18 * 1.699998 - gridFloor < 0.17152785011857357335 := by
  rw [grid_identity]
  norm_num [R]

#print axioms gains_of_prices
#print axioms grid_identity
#print axioms grid_lower
#print axioms grid_threshold
#print axioms target_of_all_price
#print axioms gap
end Article169.R74LinearPrices

