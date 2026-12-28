import Best93
import Integer91

/-! Explicit counts at the original threshold. Both exponents are strictly
larger than b170. The relaxed positive coefficient is used only in the
second existence theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Count93
open Real Finset
variable {N : ℕ}

theorem log_cut :
    log ((1-0.47606364634767593950441)/0.47606364634767593950441) ≤
      0.09581865834094002767187 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*0.47606364634767593950441) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem log_pos_cut :
    log ((1-0.47606353911717948309268)/0.47606353911717948309268) ≤
      0.09581908824819002803235 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*0.47606353911717948309268) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    (0.000003439258 + 4.06e-18) * H N + Best93.credit N +
      A90N09.refund N 0.47606364634767593950441 / 2 < (D 0.908628773378806812 N:ℝ) := by
  have h := Best93.signed hn he
  rw [P01.split 0.908628773378806812,Nat.cast_add] at h
  have hu := A90N09.bad_with_refund hn he (b:=0.908628773378806812)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_cut
  linarith only [h,hu,P13.hpos (above hn)]

theorem count_pos (hn : threshold ≤ N) (he : Even N) :
    1.17e-18 * H N < (D 0.908628382752793544 N:ℝ) := by
  have h := Best93.chen hn he
  rw [P01.split 0.908628382752793544,Nat.cast_add] at h
  have hu := A90N09.bad_with_refund hn he (b:=0.908628382752793544)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_pos_cut
  linarith only [h,hu,P13.hpos (above hn),A90N09.refund_nn hn 0.47606353911717948309268]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.908628773378806812 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,Best93.credit_nn hn he,P13.hpos (above hn),
    A90N09.refund_nn hn 0.47606364634767593950441]

theorem integer_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (Integer91.count 227157193344701703 250000000000000000 N:ℝ) := by
  rw [← Integer91.count_eq (by decide : 0 < 250000000000000000),
    show ((227157193344701703:ℕ):ℝ)/((250000000000000000:ℕ):ℝ) = 0.908628773378806812 by norm_num]
  exact explicit_count N he hn

theorem one_plus_1p908628773378806812 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu 0.908628773378806812 N := by
  have h := explicit_count N he hn
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h] at h
  exact Chen89.standard hn (by norm_num) h

theorem one_plus_1p908628382752793544 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu 0.908628382752793544 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count_pos hn he)

#print axioms explicit_count
#print axioms integer_count
#print axioms one_plus_1p908628773378806812
#print axioms one_plus_1p908628382752793544
end Article169.Count93
