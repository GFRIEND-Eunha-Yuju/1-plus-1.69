import Panel87

/-! Every bound in 'rows', 'absolute', 'budget' and 'density' is
unconditional at the explicit threshold. The final two counting
statements still require a bound on the remaining rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Close87
open Real Charge55
variable {N : ℕ}

open Close86 (gap)
open Cut87 (bill)
open Panel87 (remaining)

theorem rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.699998 ∧ 66.841366575971383557 * H N < Budget64.S N ∧
    Joint.Pooled N 1.528057371883846143 ∧ Budget64.rowFee N < 1.528057371883846143 :=
  Close86.rows N he hn

def net (N : ℕ) := bill N (remaining N) - Panel87.credit N
def left (N : ℕ) := C86N02.rest N - Panel87.credit N
def receipts (N : ℕ) := Balance87.credit N + C86N11.discount N

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Balance87.thinNet N + receipts N ≤ 1.338598 * H N := by
  unfold Balance87.thinNet receipts
  linarith only [C86N11.net_price hn he]

theorem budget (hn : threshold ≤ N) (he : Even N) :
    0.220819759868324178 * H N < net N + 0.178 * gap N := by
  unfold net
  linarith only [Panel87.bound hn he]

theorem density (hn : threshold ≤ N) (he : Even N) :
    1.24056044869845 * H N + (500/89)*Panel87.credit N <
      ((remaining N).card:ℝ) + gap N := by
  linarith only [Panel87.bound hn he,Panel87.cap hn,P13.hpos (above hn)]

def Remaining (N : ℕ) : Prop :=
  net N ≤ 0.220819759868324178 * H N ∨
  left N ≤ 0.309268195754724178 * H N ∨
  Balance87.thinNet N ≤ 0.362632359159724178 * H N ∨ Close86.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h|h|h
  · apply sub_pos.mp
    change 0 < gap N
    linarith only [h,budget hn he]
  · apply sub_pos.mp
    change 0 < gap N
    unfold left at h
    linarith only [h,Panel87.signed hn he]
  · exact Balance87.sufficient hn he (.inr h)
  exact Close86.point hn he h

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : ((remaining N).card:ℝ) ≤ 1.24056044869845 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply sub_pos.mp
  change 0 < gap N
  linarith only [h,density hn he,Panel87.credit_nn hn he]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    1.24056044869845 * H N + (500/89)*Panel87.credit N < ((remaining N).card:ℝ) ∧
    receipts N < 0.975965640840275822 * H N ∧
    0.220819759868324178 * H N < net N ∧
    0.309268195754724178 * H N < left N ∧
    0.362632359159724178 * H N < Balance87.thinNet N ∧ ¬ Close86.Remaining N := by
  have h : ¬ Remaining N := fun h => (not_lt.mpr hd) (point hn he h)
  unfold Remaining at h
  push Not at h
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  exact ⟨by linarith only [density hn he,hg],by linarith only [absolute hn he,h.2.2.1],h⟩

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
#print axioms density
#print axioms obstruction
#print axioms printed
#print axioms public_point
end Article169.Close87
