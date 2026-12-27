import Tight89
import Fine89
/-! The coefficient in Joint.Pooled is a row budget.
The unconditional result at the smaller restriction on the two primes
is stated in Fine89. The article target below is still conditional. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Close89
open Real Charge55
open Close86 (gap)
open A88N04 (three)
open Reduce88 (survivor)
open Tight89 (extra due receipts)
variable {N : ℕ}

theorem rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.699998 ∧ 66.841366575971383557 * H N < Budget64.S N ∧
    Joint.Pooled N 1.528057371883846143 ∧ Budget64.rowFee N < 1.528057371883846143 :=
  Close88.rows N he hn

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N ≤ 0.803026554259086861 * H N ∧
    Close87.left N ≤ 0.869770537145486861 * H N := by
  have h := Tight89.credit_nn hn he
  exact ⟨by linarith only [h,Tight89.net hn he],by linarith only [h,Tight89.left hn he]⟩

theorem budget (hn : threshold ≤ N) (he : Even N) :
    B89N12.profile N < 0.54739131 * H N + 0.178 * gap N ∧
    Bill88.saved N + A88N14.unusedError N + B89N14.rebate N <
      0.552642361261164787 * H N + 0.178 * gap N ∧
    receipts N < 0.560180003885486861 * H N + 0.178 * gap N :=
  ⟨B89N12.profile_bound hn he,B89N14.combined hn he,Tight89.refund hn he⟩

def Remaining (N : ℕ) : Prop :=
  Bill88.net N (survivor N) ≤ 0.091366186588897784 * H N + extra N ∨
  Bill88.net N (three N) ≤ 0.1686550553736 * H N + extra N ∨
  Close87.net N ≤ 0.2329065503736 * H N + A88N14.unusedError N + extra N ∨
  Close87.left N ≤ 0.30959053326 * H N + A88N14.unusedError N + extra N ∨
  0.54739131 * H N ≤ B89N12.profile N ∨
  0.552642361261164787 * H N ≤ Bill88.saved N + A88N14.unusedError N + B89N14.rebate N ∨
  0.560180003885486861 * H N ≤ receipts N ∨
  Close88.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  suffices 0 < gap N from sub_pos.mp this
  obtain ⟨hp,hs,hr⟩ := budget hn he
  rcases h with h|h|h|h|h|h|h|h
  · linarith only [h,Tight89.survivor hn he]
  · linarith only [h,Tight89.triples hn he]
  · linarith only [h,Tight89.panel hn he]
  · linarith only [h,Tight89.lower hn he]
  · linarith only [h,hp]
  · linarith only [h,hs]
  · linarith only [h,hr]
  exact sub_pos.mpr (Close88.point hn he h)

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.516366706237087089 * H N + due N < ((survivor N).card:ℝ) ∧
    0.950573834241032123 * H N + due N < ((three N).card:ℝ) ∧
    0.713983025600148740117 * H N < (B b170 N:ℝ) ∧
    ¬ Remaining N := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  obtain ⟨hs,ht⟩ := Tight89.density hn he
  have hc := Fine89.chen hn he
  rw [P01.split b170, Nat.cast_add] at hc
  exact ⟨by linarith only [hg,hs],by linarith only [hg,ht],
    by linarith only [hd,hc],mt (point hn he) (not_lt.mpr hd)⟩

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

#print axioms rows
#print axioms absolute
#print axioms budget
#print axioms obstruction
#print axioms printed
#print axioms public_point
end Article169.Close89
