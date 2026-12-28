import Rows94
import A94N02
import A94N13
import A94N18
import A94N19
import Best94

/-! The pooled and joint-AP estimates share a source. Take the better of
the two before spending the independent refunds from the signed ledger.
A second estimate uses the signed Euler correction in the balanced box. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.Focus94
open Finset Real Sift Angle Tables Pricing
open A94N02 (firstFour cap7)
variable {N : ℕ}

theorem pooled (hn : threshold ≤ N) (he : Even N) :
    (R - 18 * Pooled92.fee N) * H N + Rows93.gain N + Rows94.gain N < Budget64.S N := by
  have hp := P13.hpos (above hn)
  have h := Rows94.lower hn he
  unfold Rows93.fee at h
  have eq : (R - 18 * (Pooled92.fee N - Rows93.gain N / H N / 18)) * H N =
      (R - 18 * Pooled92.fee N) * H N + Rows93.gain N := by
    field_simp [hp.ne']
    ring
  rw [eq] at h
  exact h

def limit (N : ℕ) := Rows93.limit N + max (Rows94.gain N) (A94N13.boost N) + A94N18.gain N

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Rows93.cap N + Rows94.gain N + A94N18.gain N - Top.total N) / 18 <
      (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hu : (OffDiagonal.count N:ℝ) = (Budget64.price + Budget64.edgeFee N) * H N := by
    rw [Budget64.edgeFee,add_sub_cancel,div_mul_cancel₀ _ hp.ne']
  have heq : Budget64.edgeFee N * H N = Pooled92.estimate N * H N +
      A93N10.defect N - (A93N10.hits N).card := by
    rw [A93N10.edge_exact hn,add_mul,div_mul_cancel₀ _ hp.ne',add_sub_assoc]
  have hl := A94N18.ledger_full hn
  unfold Sharp54.bill at hl
  unfold A94N18.gain Rows93.cap Pooled92.cap Pooled92.room
  linarith only [hl,pooled hn he,hu,heq,mul_lt_mul_of_pos_right A94N18.numerical hp,hp]

theorem ranked (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (limit N - Rows93.ranks N) / 18 < (D b170 N:ℝ) := by
  unfold limit
  rcases le_total (A94N13.boost N) (Rows94.gain N) with h|h
  · rw [max_eq_left h]
    unfold Rows93.limit Rows93.ranks
    linarith only [margin hn he,A93N02.total_upper hn he]
  rw [max_eq_right h]
  have hp := P13.hpos (above hn)
  have hu : (OffDiagonal.count N:ℝ) = (Budget64.price + Budget64.edgeFee N) * H N := by
    rw [Budget64.edgeFee,add_sub_cancel,div_mul_cancel₀ _ hp.ne']
  have heq : Budget64.edgeFee N * H N = Pooled92.estimate N * H N +
      A93N10.defect N - (A93N10.hits N).card := by
    rw [A93N10.edge_exact hn,add_mul,div_mul_cancel₀ _ hp.ne',add_sub_assoc]
  have hl := A94N18.ledger_full hn
  unfold Sharp54.bill at hl
  unfold A94N18.gain Rows93.limit Rows93.cap Pooled92.cap Pooled92.room
  linarith only [hl,A94N13.lower hn he,hu,heq,mul_lt_mul_of_pos_right A94N18.numerical hp,hp,
    A94N13.total_eq N]

theorem four (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (limit N - (firstFour N + cap7 N)) / 18 < (D b170 N:ℝ) := by
  have h := ranked hn he
  have eq : Rows93.ranks N = firstFour N + reduced N (charge N) 7 := by
    unfold Rows93.ranks firstFour
    rw [show Ico 3 8 = insert 7 (Ico 3 7 : Finset ℕ) by decide,
      sum_insert (by decide : 7 ∉ (Ico 3 7 : Finset ℕ)), add_comm]
  rw [eq] at h
  linarith only [h,A94N02.rank_seven hn he]

def balance (N : ℕ) := max (Best94.limit N) (A94N19.limit N + 2 * Best94.increase N)

theorem euler (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (balance N - A90N09.Joint.mass N * (B90N09.box N).card) / 2 < (D b170 N:ℝ) := by
  unfold balance
  rcases le_total (A94N19.limit N + 2 * Best94.increase N) (Best94.limit N) with h|h
  · rw [max_eq_left h]
    exact Best94.margin hn he
  rw [max_eq_right h]
  have hb := (A94N19.angular_segment hn he).2
  unfold A94N19.baseB A94N19.model at hb
  have h₁ := Best94.signed hn he
  rw [P01.split b170,Nat.cast_add] at h₁
  unfold A94N19.limit Best94.increase
  linarith only [hb,h₁,P13.hpos (above hn)]

#print axioms margin
#print axioms ranked
#print axioms four
#print axioms euler
end Article169.Focus94
