import Precision91
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.Fine91
open Finset Real
open A90N18 (core wing Y)
open Mix90 (returned)
variable {N : ℕ}

theorem wing_cap (hn : threshold ≤ N) (he : Even N) :
    ((wing N Y).card:ℝ) ≤
      (8.000000000000000016 * 0.6598996726923891996726917293 + 1/10^99) * H N :=
  Precision91.wing_bound hn he E90N01.cover (E90N01.region_count hn)

theorem core_cap (hn : threshold ≤ N) (he : Even N) :
    ((core N Y).card:ℝ) ≤
      (8.000000000000000016 * 0.002210369061007841 + 1/10^99) * H N :=
  Precision91.core_bound hn he E90N02.cover (E90N02.region_count hn)


/-- Both large prime switches now use the same rate. -/
theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.761969344433422124706 * H N + 2/3 * A78N17.plus00 N < (D12 N:ℝ) := by
  linarith only [A90N18.joint_lower hn he,Anchor90.weighted hn,A90N08.net hn he,
    wing_cap hn he,core_cap hn he,Precision91.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.761969344433422124706 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,A78N17.plus_nonneg N]

theorem log_cut :
    log ((1-0.476206550097930864447)/0.476206550097930864447) ≤ 0.095245738146927066290 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476206550097930864447) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.0000034392580055 * H N < (D 0.90914949430346 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.90914949430346, Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.90914949430346) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',A90N09.refund_nn hn 0.476206550097930864447,P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.90914949430346 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p90914949430346 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.90914949430346 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms chen
#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p90914949430346
end Article169.Fine91
