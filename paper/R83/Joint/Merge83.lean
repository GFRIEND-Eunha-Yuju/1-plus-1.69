import Close82
import B81N10
import B81N19

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical

namespace Article169.Merge83
open Finset Real Sift Charge55 BQ16
open A79N10 (rest)
open B81N10 (premium spare outside extraErr)
open private Article169.B81N10.early
  Article169.B81N10.outside_eq
  Article169.B81N10.tariff8
  Article169.B81N10.lower
  Article169.B81N10.fee
  Article169.B81N10.extra_total from B81N10
open private Article169.B81N19.pooled from B81N19
open private Article169.A81N10.pooled from A81N10
open private Article169.A80N10.balance_raw from A80N10
open private Article169.A79N10.scale from A79N10
open private Article169.R66A14.X from R66A14

variable {N : ℕ}

def p8 (N : ℕ) :=
  2.9056603 * cross N 0 8 +
  1.9371069 * cross N 1 8 +
  1.6142557 * cross N 2 8

theorem lower8 (hn : threshold ≤ N) (he : Even N) :
    0.0051193195181421431 *
      (T09.X N * Q11.density (small N ordinary)) ≤
    p8 N + 2.9056603 * extraErr N := by
  have a := Article169.B81N10.lower hn he
    (i:=0) (j:=8) (by decide) (by decide)
    (by decide +kernel) (by decide)
    (r:=1349443380/10^12) (by decide +kernel)
  have b := Article169.B81N10.lower hn he
    (i:=1) (j:=8) (by decide) (by decide)
    (by decide +kernel) (by decide)
    (r:=552496048/10^12) (by decide +kernel)
  have c := Article169.B81N10.lower hn he
    (i:=2) (j:=8) (by decide) (by decide)
    (by decide +kernel) (by decide)
    (r:=79325447/10^12) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_pow,
    Rat.cast_ofNat] at a b c
  unfold Article169.R66A14.X at a b c
  have nn (i j : ℕ) :
      0 ≤ Article169.B81N10.fee N i j :=
    sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [p8,Article169.B81N10.extra_total]
  linarith only [a,b,c,nn 0 9,nn 1 8,
    nn 1 9,nn 2 8,nn 2 9]

theorem transfer8 (N : ℕ) :
    p8 N ≤ premium N + spare N - outside N +
      A80N10.otherToll N := by
  rw [Article169.B81N10.outside_eq,A80N10.otherToll,
    show V20.survivors N \ rest N =
      (V20.survivors N).filter fun p ↦ p ∉ rest N by
        ext; simp, sum_filter]
  unfold p8 premium spare cross
  simp only [mul_sum,← sum_add_distrib,
    ← sum_sub_distrib,ite_not]
  refine sum_le_sum fun p hp ↦ ?_
  let z := 2.9056603 * (countAt N p 0:ℝ) +
    1.9371069 * (countAt N p 1:ℝ) +
    1.6142557 * (countAt N p 2:ℝ)
  let a := (countAt N p 8:ℝ)
  let b := (countAt N p 9:ℝ)
  have aux (u : ℝ) :
      z*a ≤ z*(a+b) +
        max 0 (u*(a+b)-z*(a+b)) -
        u*(a+b) + u*a := by
    rcases le_total z u with h|h
    · linarith only [
        mul_le_mul_of_nonneg_right h
          (show 0 ≤ a by unfold a; positivity),
        le_max_right (0:ℝ) (u*(a+b)-z*(a+b))]
    · linarith only [
        mul_le_mul_of_nonneg_right h
          (show 0 ≤ b by unfold b; positivity),
        le_max_left (0:ℝ) (u*(a+b)-z*(a+b))]
  by_cases h : p ∈ rest N
  · have ht := aux 0
    simp only [h,ite_true,zero_mul] at ht ⊢
    dsimp only [z,a,b] at ht
    linarith only [ht]
  have ht := aux 8.7169811
  have hp8 : 8.7169811 * a ≤ A80N10.toll N p := by
    unfold a
    rw [countAt,BN01.band_card hp
      (by decide : 8 < 16),A80N10.toll]
    have hx := Nat.cast_le (α:=ℝ) |>.mpr
      (Article169.B81N10.tariff8 (V20.low N (N-p)))
    rw [Nat.cast_mul,Nat.cast_ofNat] at hx
    linarith only [hx]
  simp only [h,ite_false]
  dsimp only [z,a,b] at ht
  dsimp only [a] at hp8
  linarith only [ht,hp8]

def uplift (N : ℕ) := max
  (premium N + spare N - outside N +
    9.5094336 * extraErr N)
  (0.0660511986358618075095755932403 * H N -
    A80N10.otherToll N + 6.6037733 * extraErr N)

theorem joined (hn : threshold ≤ N) (he : Even N) :
    Close82.markedLimit N - Close82.markedCost N +
      (B81N19.book N -
        min (B81N10.cost N) (B81N19.book N)) +
      uplift N + 0.000061906644 * H N <
      18 * (D b170 N : ℝ) := by
  have hj := le_min (B81N10.joint hn he)
    (B81N19.joint hn he)
  have ht := Article169.B81N10.early hn he
  have hc := Article169.B81N19.pooled hn he
  have hd := Article169.A81N10.pooled hn he
  unfold Article169.A79N10.scale at hc hd
  unfold A80N06.Early.bandSlack at ht
  unfold Close82.markedLimit Close82.markedCost
    B81N19.front uplift A80N10.reimburse
  simp only [max_def]
  split_ifs <;>
    linarith only [hj,ht,hc,hd,
      Article169.A80N10.balance_raw hn,
      B81N19.settlement hn he,
      B81N10.joint_error hn he,
      A77N10.partition N,A77N10.window_nonneg N,
      R70A12.marked_le N,R66A10.scale hn he,
      lower8 hn he,transfer8 N]

end Article169.Merge83
