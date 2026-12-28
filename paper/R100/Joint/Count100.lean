import A100N20
import Integer91

/-! Explicit counts at the original threshold. Both exponents are strictly
larger than b170. The relaxed positive coefficient is used only in the
second existence theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Count100
open Real Finset
variable {N : ℕ}

theorem log_cut :
    log ((1-0.476054069483164142315251)/0.476054069483164142315251) ≤
      0.095857053828827892918689 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*0.476054069483164142315251) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem log_pos_cut :
    log ((1-0.476053962252864825690980)/0.476053962252864825690980) ≤
      0.095857483736077892653734 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*0.476053962252864825690980) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    (0.000003439258 + 3.05275e-18) * H N +
      A90N09.refund N 0.476054069483164142315251 / 2 < (D 0.908593886803491806 N:ℝ) := by
  have h : 0.76685986988862314793598 * H N < (D12 N:ℝ) := by
    exact A100N20.d12 hn he
  rw [P01.split 0.908593886803491806,Nat.cast_add] at h
  have hu := A90N09.bad_with_refund hn he (b:=0.908593886803491806)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_cut
  linarith only [h,hu,P13.hpos (above hn)]

theorem count_pos (hn : threshold ≤ N) (he : Even N) :
    5.17238e-18 * H N < (D 0.908593496192476527 N:ℝ) := by
  have h : 0.76685986988862314793598 * H N < (D12 N:ℝ) := by
    exact A100N20.d12 hn he
  rw [P01.split 0.908593496192476527,Nat.cast_add] at h
  have hu := A90N09.bad_with_refund hn he (b:=0.908593496192476527)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_pos_cut
  linarith only [h,hu,P13.hpos (above hn),A90N09.refund_nn hn 0.476053962252864825690980]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.908593886803491806 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn),
    A90N09.refund_nn hn 0.476054069483164142315251]

theorem integer_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (Integer91.count 908593886803491806 1000000000000000000 N:ℝ) := by
  rw [← Integer91.count_eq (by decide : 0 < 1000000000000000000),
    show ((908593886803491806:ℕ):ℝ)/((1000000000000000000:ℕ):ℝ) = 0.908593886803491806 by norm_num]
  exact explicit_count N he hn

theorem one_plus_1p908593886803491806 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu 0.908593886803491806 N := by
  have h := explicit_count N he hn
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h] at h
  exact Chen89.standard hn (by norm_num) h

theorem one_plus_1p908593496192476527 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu 0.908593496192476527 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count_pos hn he)

#print axioms explicit_count
#print axioms integer_count
#print axioms one_plus_1p908593886803491806
#print axioms one_plus_1p908593496192476527
end Article169.Count100
