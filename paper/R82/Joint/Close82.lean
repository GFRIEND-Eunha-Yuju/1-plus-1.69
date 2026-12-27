import Close81
import Floor82
import Select82
import B81N14
import B81N15

/-! Explicit unconditional row bounds. The three ways to control the
remaining count are sufficient conditions and can vary with N. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2500000
open scoped Classical
namespace Article169.Close82
open Finset Real Filter Charge55 Window78
variable {N : ℕ}

theorem rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.699998 ∧ 65.2011538577 * H N < Budget64.S N ∧
    Joint.Pooled N 1.619180301 ∧ Budget64.rowFee N < 1.619180301 := by
  rw [← Nero.e] at hn
  exact ⟨Prime82.pooled N he hn,Floor82.positive hn he,Floor82.improved hn he⟩

def pairLimit (N : ℕ) := 0.2014556578011548016 * H N +
  6.19178869809677770 * (H N / log N) + Select82.refunds N

def markedCost (N : ℕ) := 55.065440500000730654405 * totalErr N +
  B81N19.book N + B81N19.remain N

def markedLimit (N : ℕ) := B81N19.front N - 0.000061906644 * H N + A81N10.excess N +
  18 * A81N19.survivors N + 18 * A79N10.shortCount N + A80N06.Early.gain N +
  12.679245 * B76N17.singleErr N + 9.5094336 * Next75A17.pairErr N + A80N10.reimburse N

def rankLimit (N : ℕ) := 0.19873520822004550069 * H N +
  6.1871861923367841119 * (H N / log N) + B81N14.kept N

theorem pair (hn : threshold ≤ N) (he : Even N)
    (h : cost N + Select82.charge N ≤ pairLimit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold pairLimit at h
  linarith only [h,Select82.effective hn he]

theorem marked (hn : threshold ≤ N) (he : Even N) (h : markedCost N ≤ markedLimit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold markedCost markedLimit at h
  linarith only [h,B81N19.count hn he]

theorem rank (hn : threshold ≤ N) (he : Even N)
    (h : B81N14.remaining N + 3.00000000000004 * totalErr N ≤ rankLimit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold rankLimit at h
  linarith only [h,B81N14.improved hn he]

/-- In the ordinary case the measured error is absorbed entirely.
No assumption on the absence of a zero is made in `rows`. -/
theorem plain (hn : threshold ≤ N) (he : Even N) (hm : Choice81.Valid N Choice81.plain) :
    0.20032967323 * H N - cost N + Select82.refunds N + (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∧
    0.00121277 * H N - shortNet N + Window79.shortGain N + (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∧
    0.19817720822 * H N - B81N14.remaining N + (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have herr := Floor82.plain_error hn he hm
  have hk := A81N16.kept_nn hn he
  refine ⟨?_,?_,?_⟩
  · linarith only [hp,hh,herr,hk,Select82.simplified hn he]
  · have hc : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) := Nat.cast_le.mpr
      (Band59.lower_count hn (show Band59.index ≤ b170 by norm_num [Band59.index,b170]))
    linarith only [hp,hh,herr,hk,hc,A81N16.short_precise hn he,A81N16.short_budget hn]
  linarith only [hp,hh,herr,B81N14.kept_nn hn he,B81N14.improved hn he]

def Remaining (N : ℕ) : Prop :=
  cost N + Select82.charge N ≤ pairLimit N ∨ markedCost N ≤ markedLimit N ∨
  B81N14.remaining N + 3.00000000000004 * totalErr N ≤ rankLimit N ∨ Close81.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h|h|h
  · exact pair hn he h
  · exact marked hn he h
  · exact rank hn he h
  exact Close81.point hn he h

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


theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    Joint.Pooled N 1.699998 ∧ 65.2011538577 * H N < Budget64.S N ∧
    Budget64.rowFee N < 1.619180301 ∧
    pairLimit N < cost N + Select82.charge N ∧ markedLimit N < markedCost N ∧
    rankLimit N < B81N14.remaining N + 3.00000000000004 * totalErr N ∧ ¬ Close81.Remaining N := by
  have hf : ¬ Remaining N := fun h => (not_lt.mpr hd) (point hn he h)
  unfold Remaining at hf
  push Not at hf
  exact ⟨Prime82.pooled N he hn,Floor82.positive hn he,(Floor82.improved hn he).2,hf⟩

theorem alternative (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    (∃ p z, Page81.Candidate N p z) ∨
    (0.20032967323 * H N + Select82.refunds N < cost N ∧
     0.00121277 * H N + Window79.shortGain N < shortNet N ∧
     0.19817720822 * H N < B81N14.remaining N) := by
  by_cases hc : ∃ p z, Page81.Candidate N p z
  · exact Or.inl hc
  obtain ⟨a,b,c⟩ := plain hn he (.inl ⟨hc,rfl⟩)
  exact Or.inr ⟨by linarith only [hd,a], by linarith only [hd,b], by linarith only [hd,c]⟩

