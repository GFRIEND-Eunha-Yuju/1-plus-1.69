import R70A10

/-! An actual-prime refinement of the charged rank-seven estimate.
For a positive charged residual, R70A10 forces the single table shape
[0,0,0,0,0,12,13]. The amount paid above the uniform floor is retained as
an explicit refund instead of being discarded in charged_sum. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.R71A06
open Finset Filter Tables Sift Angle Pricing Charge55 R66A20 BQ16
open Article169.R70A10
open private Article169.R66A20.subset_pool Article169.R66A20.label from R66A20
variable {N q : ℕ}

def refund_piece (N q : ℕ) : ℝ :=
  if 0 < U20.residual N (N-q) then
    min (pay (charge N) (N-q) - 0.7924528) 1.9245281
  else 0

def actual_refund (N : ℕ) : ℝ :=
  ∑ q ∈ R70A10.charged N, refund_piece N q

theorem refund_piece_nonneg (hq : q ∈ R70A10.charged N) :
    0 ≤ refund_piece N q := by
  have hp := pay_floor (mem_filter.mp hq).2
  unfold refund_piece
  split
  · exact le_min (by linarith) (by norm_num)
  · positivity

theorem actual_prime (hq : q ∈ R70A10.charged N) :
    U20.residual N (N-q) + refund_piece N q ≤
      0.19245281 * (((word N q).count 0).choose 3 : ℝ) := by
  have hq' := mem_filter.mp hq
  have hz : 0 ≤ U20.residual N (N-q) := by
    unfold U20.residual
    exact le_max_right _ _
  by_cases hr : 0 < U20.residual N (N-q)
  · obtain ⟨hs,hv⟩ := charged_shape hq'.1 hq'.2 hr
    have hp := pay_floor hq'.2
    have hm : min (pay (charge N) (N-q) - 0.7924528) 1.9245281 ≤
        pay (charge N) (N-q) - 0.7924528 := min_le_left _ _
    simp [refund_piece,hr,hs]
    rw [show Nat.choose 5 3 = 10 by decide]
    norm_num
    linarith only [hv,hp,hm]
  · have heq : U20.residual N (N-q) = 0 :=
      le_antisymm (le_of_not_gt hr) hz
    have ho := charged_point hq'.1 hq'.2
    simpa [refund_piece,hr,heq] using ho

theorem actual_refund_nonneg (N : ℕ) : 0 ≤ actual_refund N := by
  unfold actual_refund
  exact sum_nonneg fun q hq ↦ refund_piece_nonneg hq

theorem charged_actual (hn : threshold ≤ N) :
    (∑ q ∈ R70A10.charged N, U20.residual N (N-q)) + actual_refund N ≤
      0.19245281 * Base58.triples N := by
  have hs : R70A10.charged N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.R66A20.subset_pool hn)
  unfold actual_refund
  rw [Base58.triples,mul_sum,← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity))
  refine sum_le_sum fun q hq ↦ ?_
  have h := actual_prime hq
  rw [Article169.R66A20.label (hs hq) (by decide : 0 < 8)] at h
  exact h

theorem charged_actual_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ R70A10.charged N, U20.residual N (N-q)) + actual_refund N ≤
      0.00399510393434722922 * H N + 0.57735843 * totalErr N := by
  linarith only [charged_actual hn,R66A10.explicit000 hn he]

#print axioms actual_prime
#print axioms charged_actual
#print axioms charged_actual_bound
end Article169.R71A06
