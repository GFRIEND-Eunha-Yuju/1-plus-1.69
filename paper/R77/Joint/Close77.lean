import Strip77
import Sieve77

/-! Unconditional consequences of a failure of the printed count, and
four ways to discharge it at a fixed even integer. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.Close77
open Finset Charge55 Filter
variable {N : ℕ}

def Remaining (N : ℕ) : Prop :=
  Strip77.rest N + 35.529 * totalErr N ≤
    0.00163124594554088 * H N + 0.63727510571630905 * (H N / Real.log N) ∨
  (500/89) * Support77.charge N + (OffDiagonal.count N:ℝ) + 12.849 * totalErr N ≤
    5.30193921588679420 * H N + 5.33397277596680 * (H N / Real.log N) ∨
  Strip77.cost N + (OffDiagonal.count N:ℝ) + 44.22 * totalErr N ≤
    5.31683291940674454 * H N + 5.963748024437799 * (H N / Real.log N) ∨
  Sieve76.marked N + 61.093877400000585040524 * totalErr N ≤
    19.538670408316411390827 * H N + Ledger77.refund N + A77N10.bonus N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h|h|h
  · linarith only [h,Strip77.short hn he (show Band59.index ≤ b170 by norm_num [Band59.index,b170])]
  · linarith only [h,Reduced77.without_first hn he,Reduced77.split hn,
      Nat.cast_nonneg (α:=ℝ) (Band59.short N).card]
  · linarith only [h,Strip77.count hn he]
  · linarith only [h,Sieve77.marked hn he]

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

theorem obstruction : ∀ᶠ N : ℕ in atTop, Even N →
    (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N →
    0.00163124594554087 * H N < Strip77.rest N ∧
    0.04850080720142489 * H N + A77N09.gain N < (500/89) * Support77.charge N ∧
    0.06339451072137523 * H N + A77N09.gain N < Strip77.cost N ∧
    19.53867040831641139082 * H N + Ledger77.refund N + A77N10.bonus N <
      Sieve76.marked N := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,Strip77.eventual,
    Reduced77.obstruction] with N hn hb hu hr he hd
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have ht := Band55.small_error hn hb
  refine ⟨?_,(hr he hd).1,?_,?_⟩
  · linarith only [Strip77.short hn he (show Band59.index ≤ b170 by norm_num [Band59.index,b170]),
      hd,hp,hq,ht]
  · linarith only [hu he,hd,hq]
  · linarith only [Sieve77.marked hn he,hd,hp,ht]

#print axioms obstruction
#print axioms printed
end Article169.Close77
