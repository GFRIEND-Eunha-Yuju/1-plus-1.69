import Conductor79
import Window79
import A79N06

/-! The new sufficient alternatives use the same normalization of
the article count. Older alternatives remain available independently. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Close79
open Finset Charge55 Filter
variable {N : ℕ}

def Remaining (N : ℕ) : Prop :=
  Window78.shortNet N + 4.00000000000004 * totalErr N ≤
    0.00185884849041234 * H N + 0.63745000412080076 * (H N / Real.log N) + Window79.shortGain N ∨
  Window78.cost N + 4.00000000000005 * totalErr N ≤
    0.19683563194911399 * H N + 6.18768587804092732 * (H N / Real.log N) + Window78.credit N +
      Window79.extra N + Window79.pairGain N + Window79.offGain N ∨
  Sieve76.marked N + 40.504052400000585040524 * totalErr N + 5.051954500000050519545 * A77N10.restErr N ≤
    23.620281798383568973607 * H N + Ledger77.refund N + A77N10.bonus N + A78N06.saving N +
      A79N06.rowCredit N + 21.0283466 * A78N17.plus00 N ∨
  Sieve76.marked N + 37.255406900000552554069 * totalErr N ≤
    20.757868458190015363027 * H N + Ledger77.refund N + A79N17.bonus N ∨
  Close78.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h|h|h|h
  · refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
      (show Band59.index ≤ b170 by norm_num [Band59.index,b170])))
    linarith only [h,Window79.short hn he]
  · linarith only [h,Window79.effective hn he]
  · linarith only [h,A79N06.marked_local hn he]
  · exact A79N17.count_of_marked hn he h
  · exact Close78.point hn he h

theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N → Remaining N) : Statement312 :=
  fun N he hn ↦ point hn he (h N he hn)

theorem public_point (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N)
    (h : Remaining N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D GoldbachBelowTwo.b170 N:ℝ) ∧
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← Nero.e] at hn
  rw [← Nero.h, ← Nero.d]
  have hd := point hn he h
  exact ⟨hd,(Nero.positive b170 N).mp (positive_count (above hn) (by norm_num) hd)⟩

/-- A sufficiently large counterexample necessarily passes both pooled
tests but violates the new short, combined, and marked budgets. -/
theorem obstruction : ∀ᶠ N : ℕ in atTop, Even N →
    (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N →
    Joint.Pooled N 1.618844375186156682 ∧ Joint.Pooled N 1.699998 ∧
    0.00195838045676233 * H N + 0.63745000412080076 * (H N / Real.log N) +
      A79N16.orient N + A79N08.returned N + A79N08.shortChoice N < Window78.shortNet N ∧
    0.19690367335369399 * H N + 6.18831487804092732 * (H N / Real.log N) +
      Window78.credit N + Window79.extra N + A79N16.orient N + A79N08.returned N +
      A79N08.choice N + A78N19.improvement N < Window78.cost N ∧
    23.620281798383568973606 * H N + Ledger77.refund N + A77N10.bonus N + A78N06.saving N +
      A79N06.rowCredit N + 21.0283466 * A78N17.plus00 N < Sieve76.marked N := by
  filter_upwards [eventually_ge_atTop threshold,A79N17.eventual,Prefix54.eventual,
    Window79.eventual,A79N06.eventual] with N hn hpo hb hw hm he hd
  refine ⟨(hpo he).2.1,(hpo he).2.2.2,?_,?_,?_⟩
  · have hs := Window79.short hn he
    unfold Window79.shortGain at hs
    have hc : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
      Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
    linarith only [hs,hd,hc,Band55.small_error hn hb,P13.hpos (above hn),
      le_max_right (0.277 * A79N16.orient N + 0.5 * A78N15.pairBudget N + 0.723 * A79N16.fee N 2)
        (0.00009953196635 * H N + A79N16.orient N + A79N08.returned N +
          A79N08.shortChoice N - 1.812721 * totalErr N)]
  · linarith only [hw he,hd]
  · linarith only [hm he,hd]

#print axioms printed
#print axioms public_point
#print axioms obstruction
end Article169.Close79
