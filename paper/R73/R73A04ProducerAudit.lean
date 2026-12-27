import R70A14
import R70A15
import R70A20
import R71A18

/-!
# R73A04 producer audit

This module tests whether the current R70/R71 analytic inequalities produce the
per-even short-count margin
  0.616201018111 * H N <= (Band59.short N).card.
Every bridge in this file is kernel checked. The budget premises are exposed
explicitly, so a conditional bridge is not reported as a producer.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.R73A04ProducerAudit
open Finset Filter Base59 Band59 Shift59 P13 Charge55 Finish67
variable {N : Nat}

theorem coefficient_gap_r70a15 :
    (0.616201018111 : Real) - 0.61310720108111 = 0.00309381702989 := by
  norm_num

theorem coefficient_gap_r70a20 :
    (0.616201018111 : Real) - 0.608524149417787 = 0.007676868693213 := by
  norm_num

theorem coefficient_gap_r70a14 :
    (0.616201018111 : Real) - 0.6082910996825656 = 0.0079099184284344 := by
  norm_num

theorem signed_window_required_gap :
    0 < (0.616201018111 : Real) -
      ((1.07794152495539 - 0.73315721247) /
        (0.4725 + 100 / 1149 : Real)) := by
  norm_num

/-- The R70A15 route reaches the requested short margin under its exact
remaining budget. -/
theorem target_of_r70a15_budget
    (hn : threshold <= N) (he : Even N)
    (hbudget :
      0.00309381702989 * H N +
        197.814903 * totalErr N +
        R66A11.rankWeight N 3 + R66A11.rankWeight N 4 <= 0) :
    0.616201018111 * H N <= ((Band59.short N).card : Real) := by
  have h := Article169.R70A15.short_joint hn he
  linarith

/-- The R70A20 route reaches the requested short margin under its exact
remaining budget. -/
theorem target_of_r70a20_budget
    (hn : threshold <= N) (he : Even N)
    (hbudget :
      0.007676868693213 * H N +
        196.8 * totalErr N + Finish67.charge N <= 0) :
    0.616201018111 * H N <= ((Band59.short N).card : Real) := by
  have h := Article169.R70A20.short_lower hn he
  linarith

/-- The R70A14 logarithmic route reaches the requested margin only with the
displayed H/log and charge/error budget. -/
theorem target_of_r70a14_budget
    (hn : threshold <= N) (he : Even N)
    (hbudget :
      0.0079099184284344 * H N -
          0.604050547611669 * (H N / Real.log N) +
          196.8 * totalErr N + Finish67.charge N <= 0) :
    0.616201018111 * H N <= ((Band59.short N).card : Real) := by
  have h := Article169.R70A14.short_lower hn he
  linarith

/-- Exact current output of R70A15. This is the remaining error expression
before the requested coefficient can be obtained. -/
theorem r70a15_exact_lower
    (hn : threshold <= N) (he : Even N) :
    0.616201018111 * H N -
        (0.00309381702989 * H N +
          197.814903 * totalErr N +
          R66A11.rankWeight N 3 + R66A11.rankWeight N 4) <
      ((Band59.short N).card : Real) := by
  have h := Article169.R70A15.short_joint hn he
  linarith

/-- Exact current output of R70A20. -/
theorem r70a20_exact_lower
    (hn : threshold <= N) (he : Even N) :
    0.616201018111 * H N -
        (0.007676868693213 * H N +
          196.8 * totalErr N + Finish67.charge N) <
      ((Band59.short N).card : Real) := by
  have h := Article169.R70A20.short_lower hn he
  linarith

/-- Exact current output of R70A14. -/
theorem r70a14_exact_lower
    (hn : threshold <= N) (he : Even N) :
    0.616201018111 * H N -
        (0.0079099184284344 * H N -
          0.604050547611669 * (H N / Real.log N) +
          196.8 * totalErr N + Finish67.charge N) <
      ((Band59.short N).card : Real) := by
  have h := Article169.R70A14.short_lower hn he
  linarith

/-- R71A18 supplies an exact charge projection and interval bounds for the
pair moment. They do not by themselves supply the sign required by any of
the three budgets above. -/
theorem charge_projection_available
    (hn : threshold <= N) :
    Finish67.charge N =
      Article169.R70A18.lowBalance N -
        ((Article169.R70A18.free N).card : Real) +
        Article169.R70A18.medium N / 2 -
        Article169.R71A18.pairMoment N / 6 :=
  Article169.R71A18.charge_projected_by_pairMoment hn

#print axioms coefficient_gap_r70a15
#print axioms coefficient_gap_r70a20
#print axioms coefficient_gap_r70a14
#print axioms signed_window_required_gap
#print axioms target_of_r70a15_budget
#print axioms target_of_r70a20_budget
#print axioms target_of_r70a14_budget
#print axioms r70a15_exact_lower
#print axioms r70a20_exact_lower
#print axioms r70a14_exact_lower
#print axioms charge_projection_available
end Article169.R73A04ProducerAudit
