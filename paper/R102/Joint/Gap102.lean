import Unified102
import A102N17
import A102N18
import A102N20

/-! Pointwise bounds and the outstanding sufficient inequality. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.Gap102
open Finset Real
open A100N15 (window)
open Rank101 (last lower)
open Rank102 (available)
open A102N17 (tally)
open Unified102 (upper)
variable {N : ℕ}

theorem middle (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.01312749299064322322598 * H N + Gap100.reward N <
      (D b170 N:ℝ) + (window N 0.423 0.488).card := by
  have h := A102N20.chen hn he
  rw [P01.split b170,Nat.cast_add] at h
  unfold Gap100.reward
  linarith only [h,A101N15.two_wings hn he]

def net (N : ℕ) := Gap101.expanded N + A102N18.recovered N + (A102N18.inner N).card
def deficit (N : ℕ) :=
  min (Gap101.deficit N) (min ((lower N + last N - available N) / 18)
    (min (((window N 0.423 0.488).card:ℝ) - (0.01312749299064322322598 * H N + Gap100.reward N))
      ((3439258/10^12 + 1e-300) * H N - net N)))

theorem combined (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N - deficit N < (D b170 N:ℝ) := by
  rw [sub_lt_comm,deficit,lt_min_iff,lt_min_iff,lt_min_iff]
  refine ⟨sub_lt_comm.mp (Gap101.combined hn he),?_,?_,?_⟩
  · linarith only [Rank102.margin hn he]
  · linarith only [middle hn he]
  unfold net
  linarith only [A102N18.final_bound hn he]

theorem priced (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (available N - tally N - upper N) / 18 <
      (D b170 N:ℝ) := by
  linarith only [Unified102.margin hn he,(A102N17.estimates hn).1]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (h : (D b170 N:ℝ) ≤ 3439258/10^12 * H N) :
    available N < lower N + last N ∧
    available N < tally N + upper N ∧
    0.01312749299064322322598 * H N + Gap100.reward N < ((window N 0.423 0.488).card:ℝ) ∧
    net N < (3439258/10^12 + 1e-300) * H N := by
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [Rank102.margin hn he,h]
  · linarith only [priced hn he,h]
  · linarith only [middle hn he,h]
  unfold net
  linarith only [A102N18.final_bound hn he,h]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N → deficit N ≤ 0) : Statement312 := by
  intro N he hn
  linarith only [combined hn he,h N he hn]

theorem article_of_low (h : ∀ N : ℕ, Even N → threshold ≤ N →
    tally N + upper N ≤ available N) : Statement312 := by
  intro N he hn
  linarith only [priced hn he,h N he hn]

#print axioms combined
#print axioms priced
#print axioms forced
#print axioms article
#print axioms article_of_low
end Article169.Gap102

