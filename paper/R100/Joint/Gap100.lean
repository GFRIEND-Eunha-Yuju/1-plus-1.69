import Joint100
import Rank100
import A100N15
import A100N20

/-! Consequences of failure at the printed coefficient, and a pointwise
choice among independently sufficient estimates. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 512
namespace Article169.Gap100
open Finset Real
open A100N15 (window wings returned span)
open Joint100 (net costs refunds)
variable {N : ℕ}

def reward (N : ℕ) :=
  A98N20.gain N / 6 + returned N wings + span wings * A94N20.densitySave N

theorem reward_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ reward N := by
  have hg : 0 ≤ A98N20.gain N :=
    sum_nonneg fun _ _ ↦ by unfold A98N20.residual; split_ifs <;> positivity
  exact add_nonneg (add_nonneg (by positivity) (A100N15.returned_nn hn wings))
    (mul_nonneg A100N15.span_nn (A94N20.densitySave_nn hn he))

theorem middle (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.01312096814892614793598 * H N + reward N <
      (D b170 N:ℝ) + (window N 0.423 0.488).card := by
  unfold reward
  linarith only [A100N15.middle_margin hn he,A100N20.saved hn he]

def deficit (N : ℕ) :=
  min (Gap99.deficit N) (min (Rank100.shortfall N)
    (min (((window N 0.423 0.488).card:ℝ) - (0.01312096814892614793598 * H N + reward N))
    (min (costs N - refunds N - 6.946773673534642069988473588712765717195 * H N)
      ((3439258/10^12 + 3e-300) * H N - net N))))

theorem combined (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N - deficit N < (D b170 N:ℝ) := by
  rw [sub_lt_comm,deficit,lt_min_iff,lt_min_iff,lt_min_iff,lt_min_iff]
  refine ⟨sub_lt_comm.mp (Gap99.combined hn he),sub_lt_comm.mp (Rank100.margin hn he),?_,?_,?_⟩
  · linarith only [middle hn he]
  · linarith only [Joint100.cost_bound hn he]
  linarith only [Joint100.count hn he,P13.hpos (above hn)]

theorem measured (hn : threshold ≤ N) (he : Even N) :
    deficit N + net N ≤ (3439258/10^12 + 3e-300) * H N := by
  have h : deficit N ≤ (3439258/10^12 + 3e-300) * H N - net N :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  linarith only [h]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (h : (D b170 N:ℝ) ≤ 3439258/10^12 * H N) :
    (0.01312096814892614793598 * H N + reward N < ((window N 0.423 0.488).card:ℝ)) ∧
    (7.43769688425464620765080 * H N + Rank100.credits N <
      A99N13.tailDebt N + A100N02.remainder N) ∧
    (6.946773673534642069988473588712765717195 * H N + refunds N < costs N) ∧
    (net N ≤ (3439258/10^12 + 2e-300) * H N) := by
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [h,middle hn he]
  · linarith only [h,Rank100.low_triples hn he]
  · linarith only [h,Joint100.cost_bound hn he]
  linarith only [h,Joint100.count hn he]

theorem positive (hn : threshold ≤ N) (he : Even N)
    (h : 2e-300 * H N < net N) : 0 < D b170 N := by
  exact Nat.cast_pos (α:=ℝ) |>.mp (by linarith only [h,Joint100.count hn he])

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N → deficit N ≤ 0) : Statement312 := by
  intro N he hn
  linarith only [combined hn he,h N he hn]

theorem article_of_price (h : ∀ N : ℕ, Even N → threshold ≤ N →
    (3439258/10^12 + 2e-241) * H N ≤ Box100.price N) : Statement312 := by
  apply Box100.article
  intro N he hn
  linarith only [h N he hn,P13.hpos (above hn)]

#print axioms combined
#print axioms forced
#print axioms article
#print axioms article_of_price
end Article169.Gap100
