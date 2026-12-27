import Ledger90
import A90N13
import Close89
/-! The explicit unconditional exponent is in Fine90.
The row budget and the article's exponent are distinct parameters. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Close90
open Real Charge55
open Close86 (gap)
open A88N04 (three)
open Reduce88 (survivor)
open A90N09.Coupled (pairWave)
variable {N : ℕ}

theorem rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.699998 ∧ 66.841366575971383557 * H N < Budget64.S N ∧
    Joint.Pooled N 1.528057371883846143 ∧ Budget64.rowFee N < 1.528057371883846143 :=
  Close89.rows N he hn

/-- Pointwise alternatives for the remaining analytic estimate. -/
def Remaining (N : ℕ) : Prop :=
  pairWave N 4 ≤ 0.388799613559136362648 * H N + 16/3 * A78N17.plus00 N ∨
  ¬ 0.299268289900387674 * H N ≤ Ledger90.cost N ∨
  (B b170 N:ℝ) + C89N08.linearLoss N < 1.012623892075 * H N + A90N07.credit N ∨
  0.50341431130447685341 * H N ≤ Ledger90.receipts N ∨
  Close87.left N ≤ 0.31052548176 * H N + A88N14.unusedError N + Tight89.extra N ∨
  Bill88.net N (survivor N) ≤ 0.096318130382213939 * H N + Tight89.extra N ∨
  Close89.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold Remaining at h
  refine Or.elim h (fun hp ↦ ?_) (fun hr ↦ Or.elim hr ?_ ?_)
  · linarith only [hp,Ledger90.anchor hn he]
  · intro hcost
    by_contra! hd
    apply hcost
    linarith only [Ledger90.signed hn he,hd]
  intro hr
  rcases hr with hh|hh|hh|hh|hh
  · linarith only [hh,Ledger90.balance hn he]
  · apply sub_pos.mp
    change 0 < gap N
    linarith only [hh,Ledger90.receipt_bound hn he]
  · apply sub_pos.mp
    change 0 < gap N
    linarith only [hh,A90N12.lower hn he]
  · exact A90N14.test hn he (.inl hh)
  · exact Close89.point hn he hh

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.761955553866234371331 * H N + 2/3 * A78N17.plus00 N < (B b170 N:ℝ) ∧
    0.388799613559136362648 * H N + 16/3 * A78N17.plus00 N < pairWave N 4 ∧
    0.299268289900387674 * H N ≤ Ledger90.cost N ∧
    Ledger90.receipts N < 0.50341431130447685341 * H N ∧
    ¬ Remaining N := by
  have hc := Anchor90.signed hn he
  rw [P01.split b170, Nat.cast_add] at hc
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  exact ⟨by linarith only [hc,hd],by linarith only [Ledger90.anchor hn he,hd],
    by linarith only [Ledger90.signed hn he,hd],
    by linarith only [Ledger90.receipt_bound hn he,hg],mt (point hn he) (not_lt.mpr hd)⟩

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
#print axioms point
#print axioms obstruction
#print axioms printed
#print axioms public_point
end Article169.Close90

