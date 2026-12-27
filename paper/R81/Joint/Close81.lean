import Select81
import Choice81
import A81N01
import A81N08
import A81N10
import A81N17
import A81N11

/-! Count interface and the three outstanding cost estimates. Either a
short count, a pair bound or a marked bound suffices at the given N.
The previous sufficient conditions are preserved. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2500000
open scoped Classical
namespace Article169.Close81
open Finset Real Filter Charge55 Window78
variable {N : ℕ}

def shortCost (N : ℕ) := min (Close80.shortCost N - A81N08.shortSaving N)
  (min (A81N01.tightCost N - A79N01.insideGain N)
    (A81N16.shortErr N + shortNet N - Window79.shortGain N - A81N16.kept N))

def pairLimit (N : ℕ) := 0.2000309564234999983 * H N +
  6.19036441554430722 * (H N / log N) + Select81.refunds N

def markedCost (N : ℕ) := 55.065440500000730654405 * totalErr N +
  A81N10.jointCost N +
  (∑ p ∈ A81N10.openRows N \ A81N10.bandRows N, A81N10.residual N p) +
  (∑ p ∈ A81N10.bandRows N, A81N10.rate N p)

def markedLimit (N : ℕ) := 0.335840010164054812928829187 * H N +
  (∑ p ∈ A81N10.bandRows N, B76N10.debit N p) + A81N10.excess N + A81N10.other9 N +
  18 * A78N09.credit N + 18 * A79N10.shortCount N + A80N06.Early.gain N +
  12.679245 * B76N17.singleErr N + 9.5094336 * Next75A17.pairErr N + A80N10.reimburse N

theorem short_gain (hn : threshold ≤ N) (he : Even N) :
    shortCost N + 0.00047498456662 * H N ≤ Close80.shortCost N := by
  unfold shortCost
  linarith only [min_le_left (Close80.shortCost N - A81N08.shortSaving N)
    (min (A81N01.tightCost N - A79N01.insideGain N)
      (A81N16.shortErr N + shortNet N - Window79.shortGain N - A81N16.kept N)),
    A81N08.shortSaving_lower hn he]

theorem short (hn : threshold ≤ N) (he : Even N) (h : shortCost N ≤ Close80.shortLimit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hc : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) := Nat.cast_le.mpr
    (Band59.lower_count hn (show Band59.index ≤ b170 by norm_num [Band59.index,b170]))
  unfold shortCost Close80.shortLimit at h
  rw [min_le_iff,min_le_iff] at h
  rcases h with h|h|h
  · linarith only [h,hc,A81N08.close_short hn he]
  · linarith only [h,A81N01.count_best hn he]
  linarith only [h,hc,A81N16.short_precise hn he]

theorem pair (hn : threshold ≤ N) (he : Even N)
    (h : cost N + Select81.charge N ≤ pairLimit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold pairLimit at h
  linarith only [h,Select81.effective hn he]

theorem marked (hn : threshold ≤ N) (he : Even N) (h : markedCost N ≤ markedLimit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold markedCost markedLimit at h
  linarith only [h,A81N10.count hn he]

def Remaining (N : ℕ) : Prop :=
  shortCost N ≤ Close80.shortLimit N ∨ cost N + Select81.charge N ≤ pairLimit N ∨
  markedCost N ≤ markedLimit N ∨ Close80.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h|h|h
  · exact short hn he h
  · exact pair hn he h
  · exact marked hn he h
  exact Close80.point hn he h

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
    66.587100635527746095 * H N < Budget64.S N ∧
    Joint.Pooled N 1.699998 ∧ Joint.Pooled N 1.542183257464048224 ∧
    Close80.shortLimit N < shortCost N ∧ pairLimit N < cost N + Select81.charge N ∧
    markedLimit N < markedCost N ∧ ¬ Close80.Remaining N := by
  filter_upwards [eventually_ge_atTop threshold,A81N17.eventual] with N hn hp he hd
  have hf : ¬ Remaining N := fun h => (not_lt.mpr hd) (point hn he h)
  unfold Remaining at hf
  push Not at hf
  exact ⟨(hp he).1,(hp he).2.2.2,(hp he).2.1,hf⟩

