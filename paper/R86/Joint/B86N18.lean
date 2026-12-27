import A86N18

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.B86N18
open Finset Real Sift Base59 Anchor57 Charge55
open A81N14 (rough edge residual row)
open A85N18 (live otherSingles outside edgeCost roughCost relief gap rate base)
open A86N18 (refund unused spare)
open private Article169.A85N04.widened from A85N04
variable {N p : ℕ}

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund N := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hp : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold refund
  linarith only [hs,hp,Article169.A85N04.widened N,BQ14.correction_nonneg N,
    A78N17.plus_nonneg N,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem credit_nn (N : ℕ) : 0 ≤ A86N18.credit N :=
  (A85N18.relief_nn N).trans (A86N18.credit_ge N)

theorem residual_bound (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N ≤ 1.890831287 * H N := by
  linarith only [A86N18.residual_absolute hn he,A85N18.relief_nn N,
    A86N18.unused_nn N 0.001248,A86N18.spare_nn N,refund_nn hn]

#print axioms refund_nn
#print axioms residual_bound
end Article169.B86N18
