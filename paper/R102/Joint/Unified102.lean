import FifthClosed
import Pool102
import Rank102
import A102N09

/-! The estimate at the article exponent measures all three ranks together.
Each remaining term is an explicit finite sum. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.Unified102
open Finset Sift Charge55 Angle Tables Pricing
open Rank101 (last lower)
open Pool102 (due returned inc)
variable {N : ℕ}

theorem five (hn : threshold ≤ N) (he : Even N) :
    last N + returned FifthRows.incidence N ≤
      10.476485306053 * H N + due FifthRows.incidence N := by
  rw [Pool102.balance N FifthRows.incidence (fun _ hp =>
    (FifthRows.support FifthFees.check hn hp).1)]
  have eq : FifthRows.bill N (S14.count N) =
      ∑ p ∈ V20.survivors N, FifthRows.incidence N p := by
    unfold FifthRows.bill FifthRows.incidence
    simp only [S14.count,mul_comm (FifthRows.rate _),← nsmul_eq_mul,← sum_const,sum_filter]
    exact sum_comm
  rw [← eq]
  exact add_le_add (FifthRows.sieve hn he) le_rfl

theorem pooled (hn : threshold ≤ N) (he : Even N) :
    last N + returned inc N ≤ 23.396788795757 * H N + due inc N := by
  rw [Pool102.balance N inc (fun p hp =>
    (FifthRows.support FifthFees.check hn hp).1.trans (Pool102.dominates N p).1),
    Pool102.full]
  exact add_le_add (Pool102.sieve hn he) le_rfl

theorem clipped (hn : threshold ≤ N) :
    due inc N ≤ A102N09.clipped N 6 + A102N09.clipped N 7 := by
  rw [A102N09.clipped_full hn (Or.inl rfl : 6 = 6 ∨ 6 = 7),
      A102N09.clipped_full hn (Or.inr rfl : 7 = 6 ∨ 7 = 7),
      due,Pool102.tail,sum_union (Pool102.disj67 N)]
  apply add_le_add <;> refine sum_le_sum fun p _ => ?_ <;>
    exact max_le (le_max_right _ _) (le_max_of_le_left
      (sub_le_sub_left (Pool102.dominates N p).2 _))

theorem clipped_bound (hn : threshold ≤ N) (he : Even N) :
    last N + returned inc N ≤ 23.396788795757 * H N +
      (A102N09.clipped N 6 + A102N09.clipped N 7) :=
  (pooled hn he).trans (add_le_add le_rfl (clipped hn))

theorem ranks (hn : threshold ≤ N) (he : Even N) :
    last N + returned inc N ≤ 23.396788795757 * H N +
      (A101N09.remCost N 6 + A101N09.remCost N 7) :=
  (pooled hn he).trans (add_le_add le_rfl (Pool102.residual hn))

def upper (N : ℕ) := min (FifthMargin.limit N + FifthMargin.tail N)
  (min (10.476485306053 * H N + due FifthRows.incidence N - returned FifthRows.incidence N)
       (23.396788795757 * H N + due inc N - returned inc N))

theorem last_le (hn : threshold ≤ N) (he : Even N) : last N ≤ upper N := by
  refine le_min ?_ (le_min (le_sub_iff_add_le.mpr (five hn he))
    (le_sub_iff_add_le.mpr (pooled hn he)))
  rw [last,show Ico 5 8 = ({5,6,7} : Finset ℕ) by decide]
  norm_num [sum_insert,FifthMargin.tail]
  linarith only [FifthMargin.combined FifthFees.check hn he]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (Rank102.available N - lower N - upper N) / 18 <
      (D b170 N:ℝ) := by
  linarith only [Rank102.margin hn he,last_le hn he]

#print axioms five
#print axioms pooled
#print axioms ranks
#print axioms last_le
#print axioms margin
end Article169.Unified102

