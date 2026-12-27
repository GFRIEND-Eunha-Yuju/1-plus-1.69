import R74PairGrid

/-!
# Coefficient checks and two tests at the exact row target

All decimal identities in the first section are over the rationals.
The second section applies the real sieve statements at their stated scope.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Article169.R74PairAudit
open Filter Sift Charge55 R74PairGrid

theorem reserve_price :
    (1.8370622 : ℚ) * 0.11896954788 + 4.2307288 * 0.17077537428 +
      5.0943396 * 0.15352672811 + 4.8490566 * 0.08029428220 = 2.112527563371992076 ∧
    3 * (1.8370622 + 4.2307288 + 5.0943396 + 4.8490566 : ℚ) = 48.0335616 := by
  norm_num

theorem mass_price :
    (16.9811322 - 5.3207549 : ℚ) * 0.01651472386280223624 +
      18 * 0.9997788899 - 13.674564456348 - 4.7094340 * 0.025164090197377 -
      (30.4738637 + 5.3207547) * 0.00160891918284432 =
        4.337924202956641294216645352 ∧
    (9.076109170421324793946633 : ℚ) + 4.337924202956641294216645352 *
      12.9023389317 = 65.0454774969924900113899303792814504584 := by
  norm_num

def targetQ : ℚ :=
  66042479488916429880849833 / 700000000000000000000000 - 18 * 1.699998

theorem weights :
    0.868 * (63.55007967811129503801 : ℚ) + 0.132 * 65.04547749699249001138 =
      63.74747219020361277449484 ∧
    0.869 * (63.55007967811129503801 : ℚ) + 0.131 * 65.04547749699249001138 <
      targetQ ∧ targetQ < 63.74747219020361277449 ∧ 63.746435 < targetQ := by
  norm_num [targetQ]

def errorRatio : ℚ :=
  (65.0454774969924900113899303792814504584 - targetQ) / 469.11068400000018

theorem error_limit :
    errorRatio =
      11366619487228914089038978318712691511 / 4104718485000001575000000000000000000000 ∧
    0.00276915932938307454 < errorRatio ∧ errorRatio < 0.00276915932938307455 := by
  norm_num [errorRatio, targetQ]

variable {N : ℕ}

/-- Sufficient at the printed threshold without a Prefix54.Uniform binder.
The discrepancy bound is an input here. -/
theorem of_error (hn : threshold ≤ N) (he : Even N)
    (hd : totalErr N ≤ 0.00276915932938307454 * H N) :
    Joint.Pooled N 1.699998 := by
  have hl := R74PairGrid.finite hn he
  unfold Budget64.S at hl
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [hl, bonus_nonneg hn he, hd, P13.hpos (above hn)]

theorem eventual_blend :
    ∀ᶠ N : ℕ in atTop, Even N →
      (R - 18 * 1.699998) * H N < 63.74747219020361277449 * H N ∧
      63.74747219020361277449 * H N < Budget64.S N ∧
      Joint.Pooled N 1.699998 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  refine ⟨?_, blend hn he hb, (pooled hn he hb).2⟩
  unfold R
  linarith only [P13.hpos (above hn)]

/-- The remaining cost is not dropped when passing to the count. -/
theorem eventual_bill :
    ∀ᶠ N : ℕ in atTop, Even N →
      65.04547749699249001137 * H N + bonus N - Sharp54.bill N < 18 * (D b170 N : ℝ) ∧
      (Sharp54.bill N ≤ 65.04541559034849001137 * H N + bonus N →
        (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ)) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  have hc : 65.04547749699249001137 * H N + bonus N - Sharp54.bill N <
      18 * (D b170 N : ℝ) := by
    linarith only [count_with_bill hn he, Band55.small_error hn hb, P13.hpos (above hn)]
  exact ⟨hc, fun h ↦ by linarith only [hc, h]⟩

end Article169.R74PairAudit

