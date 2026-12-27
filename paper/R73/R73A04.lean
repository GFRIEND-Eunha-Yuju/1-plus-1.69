import R66A14
import R70A20
import Strong66

/-!
# R73A04 · current-worktree shiftedNet target audit

This file is deliberately rebased on the modules available in `work66/src`.
It does not import the historical `R61` namespace.  The exact current
shiftedNet estimate is exposed, and the remaining margin needed for the
requested coefficient is proved as a separate sufficient condition.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.R73A04
open Finset Filter Base59 Band59 Shift59 P13
variable {N : ℕ}

/-- Exact current signed-window bound available from `R66A14`. -/
theorem current_signed_window
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    shiftedNet N 0.2945 + (0.4725 + 100 / 1149) *
        ((Band59.short N).card : ℝ) < 1.07794152495539 * H N := by
  exact R66A14.signed_cap hn he hb

/-- The direct shiftedNet consequence of the current bound. -/
theorem current_shiftedNet_upper
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    shiftedNet N 0.2945 < 1.07794152495539 * H N := by
  have h := current_signed_window hn he hb
  have hs : 0 ≤ ((Band59.short N).card : ℝ) := Nat.cast_nonneg _
  linarith only [h, hs]

/-- The short-card coefficient needed to lower the current signed-window
upper bound to `0.73315721247 * H N`. -/
theorem required_short_coefficient :
    ((1.07794152495539 - 0.73315721247) /
      (0.4725 + 100 / 1149 : ℝ)) < 0.616201018111 := by
  norm_num

/-- The best current unconditional short coefficient in this worktree is
strictly below the coefficient required by the preceding route. -/
theorem current_short_coefficient_gap :
    (0.608524149417787 : ℝ) <
      (1.07794152495539 - 0.73315721247) /
        (0.4725 + 100 / 1149 : ℝ) := by
  norm_num

/-- A fresh target theorem under the exact extra short-margin obligation. -/
theorem shiftedNet_target_of_short_margin
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hshort : 0.616201018111 * H N ≤ ((Band59.short N).card : ℝ)) :
    shiftedNet N 0.2945 ≤ 0.73315721247 * H N := by
  have hw := current_signed_window hn he hb
  have hH : 0 ≤ H N := (P13.hpos (above hn)).le
  linarith only [hw, hshort, hH]

/-- The current short estimate remains charged and therefore does not meet
`shiftedNet_target_of_short_margin` by itself. -/
theorem current_short_lower
    (hn : threshold ≤ N) (he : Even N) :
    0.608524149417787 * H N - 196.8 * Charge55.totalErr N -
        Finish67.charge N < ((Band59.short N).card : ℝ) := by
  exact R70A20.short_lower hn he

/-- The current Strong66 pooled theorem is available at its printed
coefficient. -/
theorem strong66_current_pooled
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.710929119554 := by
  exact Strong66.pooled hn he hb

/-- Strong66 is available in the current tree, but its pooled result is a
separate coefficient and supplies no shiftedNet target producer. -/
theorem strong66_parameter :
    (1.699998 : ℝ) < 1.710929119554 := by
  norm_num

#print axioms current_signed_window
#print axioms current_shiftedNet_upper
#print axioms shiftedNet_target_of_short_margin
#print axioms current_short_lower
#print axioms strong66_current_pooled
#print axioms strong66_parameter
end Article169.R73A04
