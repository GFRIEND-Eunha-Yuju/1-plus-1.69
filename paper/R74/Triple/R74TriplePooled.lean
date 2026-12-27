import R74Triple36
import R74TailSieve

/-!
# Triple bounds and the signed sum

The direct substitution tightens the old sieve. The joint calculation below
keeps the same positive mass in the root, singles and both triple estimates.
Only its net coefficient is normalized. The result is a pooled error bound.
It gives no estimate for the angular or exclusion terms.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.R74TriplePooled
open Finset Filter Sift Real Charge55 Duo55
variable {N : ℕ}

theorem scale (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N ordinary) ≤ 12.902339439036902339439024 * H N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  refine ((mul_le_mul_of_nonneg_left (R70A12.density hn he) (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (R66A10.mass_le hn) (by positivity))).trans ?_
  unfold H
  exact le_of_eq (by ring)

theorem explicit_tight (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.020758875399581371646 * H N + 3 * totalErr N := by
  linarith only [R74Triple36.triples_mass hn he, scale hn he, P13.hpos (above hn)]

/-- Change only the input to the original sieve. -/
theorem direct (hn : threshold ≤ N) (he : Even N) :
    63.55007879086009 * H N + 232.26573920932482 * (H N / log N) +
      5.3207547 * Third58.refund N - 447.6854255201258 * totalErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [R70A06.sieve hn he, explicit_tight hn he, P13.hpos (above hn)]

theorem all_mass (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.025164090197377 * (T09.X N * Q11.density (small N ordinary)) +
      3 * totalErr N := by
  rw [BG17.moments_eq hn]
  exact (BM17.sieve hn he (Subset.refl _)).trans
    (add_le_add (R71A11.main_all_refined hn he) le_rfl)

/-- Collect the four terms sharing the density before bounding it. -/
theorem shared_mass (hn : threshold ≤ N) (he : Even N) :
    9.7486555215796982580302626 * H N + 2.69673276694921499878 * (H N / log N) +
      4.171014491890445124724926128 * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N -
      425.29688314000418 * totalErr N ≤
        sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [R74TailSieve.net hn he, R70A12.root_complement hn he,
    R70A12.singles_marked hn he, R74Triple36.triples_mass hn he, all_mass hn he]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    63.56449818498268232 * H N + 56.51257543029838 * (H N / log N) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N -
      425.29688314000418 * totalErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  have hp := P13.hpos (above hn)
  linarith only [shared_mass hn he, R71A08.base_tight hn he, hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem uniform_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.5644981849826823 * H N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  have hp := P13.hpos (above hn)
  have hr : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [lower hn he, hp, Band55.small_error hn hb, hr, hm,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.71010561582766288 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [uniform_lower hn he hb, P13.hpos (above hn)]

theorem row_fee (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Budget64.rowFee N ≤ 1.71010561582766288 :=
  (Budget64.exact_rows hn _).mp (pooled hn he hb)

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.71010561582766288 ∧ Budget64.rowFee N ≤ 1.71010561582766288 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨pooled hn he hb, row_fee hn he hb⟩

theorem comparison :
    (1.71010561582766288 : ℝ) < 1.710906694 ∧
      63.5644981849826823 < R - 18 * 1.699998 := by
  norm_num [R]

#print axioms explicit_tight
#print axioms direct
#print axioms shared_mass
#print axioms lower
#print axioms uniform_lower
#print axioms pooled
#print axioms row_fee
#print axioms eventual
#print axioms comparison
end Article169.R74TriplePooled
