import DBridge70
import R72PooledMono

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open scoped Classical
open GoldbachBelowTwo

namespace Article169.PooledToDBridgeFresh
open Article169
open Tables Sift Angle Bonferroni Pricing FiniteSieve

/-
The exact pointwise bridge for the target error 1.699998.
Joint.Pooled supplies the pooled lower bound. Groups, Pricing.Upper,
and the displayed fee inequality are the remaining analytic ledger inputs.
All four are explicit hypotheses of this theorem.
-/
theorem joint_pooled_to_D_b170
    {N : Nat} (hn : threshold <= N)
    {ea eb : Real}
    (hP : Joint.Pooled N (1.699998 : Real))
    (hG : Joint.Groups N ea)
    (hU : Pricing.Upper N eb)
    (hE : 1 / 10^98 <= ea)
    (hFee : (1.699998 : Real) + ea + eb + 1 / 10^98 <= 1 / 25000) :
    (3439258 : Real) / 10^12 * H N < (D b170 N : Real) := by
  exact Joint.from_groups hn hP hG hU hE hFee

/-- The same bridge followed by the already proved D-to-Li-Liu interface. -/
theorem joint_pooled_to_liliu_b170
    {N : Nat} (hn : threshold <= N)
    {ea eb : Real}
    (hP : Joint.Pooled N (1.699998 : Real))
    (hG : Joint.Groups N ea)
    (hU : Pricing.Upper N eb)
    (hE : 1 / 10^98 <= ea)
    (hFee : (1.699998 : Real) + ea + eb + 1 / 10^98 <= 1 / 25000) :
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  exact DBridge70.D_lower_to_liliu (above hn)
    (joint_pooled_to_D_b170 hn hP hG hU hE hFee)

/-
A target-sum certificate is sufficient to supply the pooled hypothesis, after
which the same explicit ledger bridge applies.
-/
theorem target_sum_to_D_b170
    {N : Nat} (hn : threshold <= N)
    {ea eb : Real}
    (hSum : (63.746435269887 : Real) * H N <=
      sumAP N (small N ordinary) (Joint.combined N))
    (hG : Joint.Groups N ea)
    (hU : Pricing.Upper N eb)
    (hE : 1 / 10^98 <= ea)
    (hFee : (1.699998 : Real) + ea + eb + 1 / 10^98 <= 1 / 25000) :
    (3439258 : Real) / 10^12 * H N < (D b170 N : Real) := by
  apply joint_pooled_to_D_b170 hn
    (R72PooledMono.pooled_of_target_sum hn hSum) hG hU hE hFee

/-
The bridge is closed as a conditional theorem. The unconditional claim
requires producers for hP, hG, hU, and hFee at every sufficiently large even N.
This theorem intentionally keeps those obligations visible.
-/
theorem bridge_shape
    {N : Nat} (hn : threshold <= N) :
    (forall {ea eb : Real}, Joint.Pooled N (1.699998 : Real) ->
      Joint.Groups N ea -> Pricing.Upper N eb ->
      1 / 10^98 <= ea ->
      (1.699998 : Real) + ea + eb + 1 / 10^98 <= 1 / 25000 ->
      (3439258 : Real) / 10^12 * H N < (D b170 N : Real)) := by
  intro ea eb hP hG hU hE hFee
  exact joint_pooled_to_D_b170 hn hP hG hU hE hFee

#print axioms joint_pooled_to_D_b170
#print axioms joint_pooled_to_liliu_b170
#print axioms target_sum_to_D_b170
#print axioms bridge_shape

end Article169.PooledToDBridgeFresh
