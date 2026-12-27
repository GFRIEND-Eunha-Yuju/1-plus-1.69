import A77N06
import A77N10
import A77N12
import A77N17
import Combine77

/-! The same error is used to estimate the signed ledger and its empty
rows. Keep both the unspent cap on short complements and the window rebate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000
open scoped Classical
namespace Article169.Sieve77
open Finset Sift Charge55 Filter
open B76N17 (singleErr)
open Next75A17 (pairErr tripleErr cap pureErr)
variable {N : ℕ}

theorem pooled_of_error (hn : threshold ≤ N) (he : Even N)
    (h : totalErr N ≤ 0.03253601000935197 * H N) : Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hs := A77N17.floor_bound hn he
  unfold Budget64.S at hs
  unfold R
  linarith only [hs,h,P13.hpos (above hn)]

theorem pooled_tail (hn : threshold ≤ N) (he : Even N)
    (h : A77N12.rest N 0.037228 ≤ 0.000130525129351969 * H N) :
    Joint.Pooled N 1.699998 := by
  apply pooled_of_error hn he
  linarith only [h,A77N12.total_split hn he (by norm_num : (0:ℝ) ≤ 0.037228),P13.hpos (above hn)]

theorem two_parts (hn : threshold ≤ N) (he : Even N)
    (h : 1.0000001 / (Real.log N)^2 * A77N12.harmonicError N 0.01 + A77N12.terminal N ≤
      0.023831410009351969 * H N) : Joint.Pooled N 1.699998 := by
  apply pooled_of_error hn he
  linarith only [h,A77N12.three_parts hn he (le_refl 0.01),P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    65.064275524186349837 * H N < Budget64.S N ∧
    Joint.Pooled N 1.626784652538570238 ∧ Budget64.rowFee N ≤ 1.626784652538570238 ∧
    Joint.Pooled N 1.699998 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have hs := A77N17.lower hn he hb
  have hj : Joint.Pooled N 1.626784652538570238 := by
    refine ⟨(small N ordinary).card, ?_⟩
    rw [Joint.full_lower]
    unfold Budget64.S at hs
    unfold R
    linarith only [hs,hp]
  exact ⟨hs,hj,(Budget64.exact_rows hn _).mp hj,pooled_of_error hn he
    (by linarith only [hp,Band55.small_error hn hb])⟩

theorem joint (hn : threshold ≤ N) (he : Even N) :
    65.064275524186349838 * (H N + 0.999999999999 * (H N / Real.log N)) +
      5.3207547 * Third58.refund N + 28.8436751 * pairErr N + 25.6738637 * singleErr N +
      40.504052400000405040524 * A77N10.windowErr N -
      18.00000000000018 * totalErr N - 22.504052400000405040524 * R70A12.markedErr N ≤
      Budget64.S N := by
  obtain ⟨h,h'⟩ := Next75A17.pure_bounds hn he
  linarith only [A77N17.directional hn he,A77N10.joint_error hn he,A77N10.partition N,h',
    (le_max_right _ _).trans h]

theorem gross (hn : threshold ≤ N) (he : Even N) :
    65.064275524186349837 * H N - 40.504052400000585040524 * totalErr N -
      Pool76.bill N + Ledger77.refund N < 18 * (D b170 N:ℝ) := by
  linarith only [A77N17.floor_bound hn he,Ledger77.account hn,P13.hpos (above hn)]

theorem low (hn : threshold ≤ N) (he : Even N) :
    52.169427558410411390827 * H N - 61.093877400000585040524 * totalErr N -
      Sieve76.low N + Ledger77.refund N < 18 * (D b170 N:ℝ) := by
  have h := gross hn he
  have hh := A77N06.bill hn he
  unfold B76N06.low at hh
  unfold Pool76.bill at h
  unfold Sieve76.low
  linarith only [h,hh]

theorem marked (hn : threshold ≤ N) (he : Even N) :
    19.538732314960411390827 * H N - 61.093877400000585040524 * totalErr N -
      Sieve76.marked N + Ledger77.refund N + A77N10.bonus N < 18 * (D b170 N:ℝ) := by
  have h := A77N06.bill hn he
  rw [B76N06.low,A76N10.split_low] at h
  have ht := Ledger77.account hn
  unfold Pool76.bill at ht
  unfold A77N10.bonus Sieve76.marked
  have hp := P13.hpos (above hn)
  linarith only [joint hn he,A77N10.empty_local hn he,ht,h,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem paid (hn : threshold ≤ N) (he : Even N) :
    95.594079701165345 * H N + 30.035886973990257 * (H N / Real.log N) -
      875.576 * totalErr N - (Pool76.bill N + Combine77.debit N) < 18 * (D b170 N:ℝ) := by
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [gross hn he,Combine77.refund hn he,ht,P13.hpos (above hn)]

#print axioms eventual
#print axioms marked
#print axioms paid
end Article169.Sieve77
