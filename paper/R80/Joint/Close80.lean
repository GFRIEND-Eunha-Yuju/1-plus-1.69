import Select80
import Scale80
import A80N10
import A80N15

/-! Three cost tests for the article count, with the previous routes
retained. Positivity of the pooled sieve is not used as a substitute for
an upper estimate on the charged rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.Close80
open Real Finset Filter Charge55 Window78
variable {N : ℕ}

def shortCost (N : ℕ) := min
  (shortNet N + 3.89930000000004 * totalErr N - Window79.shortGain N)
  (A80N08.residual N 0.228218 + 4.00000000000004 * totalErr N -
    A79N16.fee N 1 - A79N16.fee N 2 - A80N08.unused N - A80N08.shortReturn N +
    0.00185478794165 * H N)

def shortLimit (N : ℕ) := 0.00185884849041234 * H N + 0.63745000412080076 * (H N / log N)

def pairLimit (N : ℕ) := 0.1993769983024887624 * H N + 6.18971045742329664 * (H N / log N) +
  Select80.refunds N

def markedCost (N : ℕ) := Sieve76.marked N + 40.504052400000585040524 * totalErr N +
  5.051954500000050519545 * A77N10.restErr N

def markedLimit (N : ℕ) := 24.647476363507023378637 * H N + Ledger77.refund N + A77N10.bonus N +
  A78N06.saving N + A79N06.rowCredit N + A80N06.cellCredit N + 21.0283466 * A78N17.plus00 N +
  A79N17.singleCredit N + A80N06.tripleCredit N + A80N06.Reserve.payment N

theorem short (hn : threshold ≤ N) (he : Even N) (h : shortCost N ≤ shortLimit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (show Band59.index ≤ b170 by norm_num [Band59.index,b170])))
  unfold shortCost shortLimit at h
  rcases min_le_iff.mp h with h|h
  · linarith only [h,A80N16.short hn he]
  linarith only [h,A80N08.short_228218 hn he]

theorem marked (hn : threshold ≤ N) (he : Even N) (h : markedCost N ≤ markedLimit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold markedCost markedLimit at h
  linarith only [h,A80N06.marked_local hn he]

def Remaining (N : ℕ) : Prop :=
  shortCost N ≤ shortLimit N ∨
  cost N + Select80.charge N ≤ pairLimit N ∨
  markedCost N ≤ markedLimit N ∨
  cost N + 4.00000000000005 * totalErr N ≤ 0.19889586687517359242081728463746909 * H N +
    6.18922932599598195 * (H N / log N) + Window80.credit80 N ∨
  Close79.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h|h|h|h
  · exact short hn he h
  · exact Select80.count hn he h
  · exact marked hn he h
  · exact Window80.count hn he h
  exact Close79.point hn he h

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
    Single80.Test N ∧ Joint.Pooled N 1.699998 ∧ Joint.Pooled N 1.573486266181120033 ∧
    shortLimit N < shortCost N ∧ pairLimit N < cost N + Select80.charge N ∧
    markedLimit N < markedCost N ∧ ¬ Close79.Remaining N := by
  filter_upwards [eventually_ge_atTop threshold,Scale80.eventual,A80N17.eventual] with N hn ht hp he hd
  have hf : ¬ Remaining N := fun h => (not_lt.mpr hd) (point hn he h)
  unfold Remaining at hf
  push Not at hf
  exact ⟨ht,(hp he).2.2.2,(hp he).2.1,hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.2⟩

#print axioms printed
#print axioms public_point
#print axioms obstruction
end Article169.Close80
