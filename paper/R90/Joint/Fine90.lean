import Anchor90
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.Fine90
open Finset Real
open Anchor90 (chen)
variable {N : ℕ}
theorem log_cut :
    log ((1-0.476206971423892124258)/0.476206971423892124258) ≤ 0.095244049018095505916 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476206971423892124258) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.0000034392580191 * H N < (D 0.90915102997538 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.90915102997538, Nat.cast_add] at h
  have h' := Fine89.excluded hn he (b:=0.90915102997538) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.90915102997538 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p90915102997538 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.90915102997538 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p90915102997538
end Article169.Fine90
