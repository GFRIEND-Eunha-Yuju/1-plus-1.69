import R66A10

/-! R71A11 tightens the all-triples quadrature constant by consuming the
remaining exact slack in the certified 95-cell endpoint table.  The sieve,
normalization, and error transfer remain explicit. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.R71A11
open Finset Filter Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.R66A10.edge Article169.R66A10.spanQ Article169.R66A10.width
  Article169.R66A10.limit Article169.R66A10.hiWt Article169.R66A10.loWt
  Article169.R66A10.node Article169.R66A10.c Article169.R66A10.F
  Article169.R66A10.quad Article169.R66A10.axis Article169.R66A10.quadQ
  Article169.R66A10.valueQ Article169.R66A10.tile Article169.R66A10.endpoints
  Article169.R66A10.prime Article169.R66A10.tile_nonneg Article169.R66A10.gap
  Article169.R66A10.gap_bounds Article169.R66A10.weights Article169.R66A10.window
  Article169.R66A10.f_nonneg Article169.R66A10.axis_le Article169.R66A10.axis_mono
  Article169.R66A10.quad_mono Article169.R66A10.exchange Article169.R66A10.integrated
  Article169.R66A10.factor Article169.R66A10.major Article169.R66A10.main_le
  Article169.R66A10.Cover Article169.R66A10.coverAll Article169.R66A10.address
  Article169.R66A10.shift Article169.R66A10.inner Article169.R66A10.weighted
  Article169.R66A10.cost Article169.R66A10.compression Article169.R66A10.rowAll
  Article169.R66A10.rows from R66A10
open private Article169.R66A10.actual from R66A10
variable {N : ℕ}

/-- The existing 95-cell certificate has enough exact rational slack for the
smaller value below.   checks all 286 compressed rows. -/
private theorem numeric_refined :
    Article169.R66A10.valueQ 95 ≤ 6 * 0.025164090197377 := by
  refine (Article169.R66A10.compression Article169.R66A10.rowAll
    (by decide : 95 ≤ 95) ?_ Article169.R66A10.rows).trans ?_
  all_goals decide +kernel

/-- Refined all-band main sum, with the 95-cell table unchanged and its exact
rational endpoint slack made explicit. -/
theorem main_all_refined (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (early N).powersetCard 3, BG17.main N t) ≤
      0.025164090197377 * (T09.X N * Q11.density (small N ordinary)) := by
  refine Article169.R66A10.main_le hn he (Article169.R66A10.coverAll hn) ?_
  have h := (Rat.cast_le (K := ℝ)).mpr numeric_refined
  norm_num at h ⊢
  exact h

/-- Actual all-triples upper bound with the refined quadrature coefficient. -/
theorem explicit_all_refined (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.3246756359371 * H N + 3 * totalErr N := by
  rw [BG17.moments_eq hn]
  exact Article169.R66A10.actual hn he (Subset.refl _) (by norm_num)
    (main_all_refined hn he) (by norm_num)

#print axioms main_all_refined
#print axioms explicit_all_refined
end Article169.R71A11
