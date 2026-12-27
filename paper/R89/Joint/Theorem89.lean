import Balance89
import C89N02

/-! Explicit unbalanced prime plus almost prime bounds.
No hypothesis beyond the argument range and parity. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Chen89
open Finset Real
open C89N03 (M T)
variable {N : ℕ}

theorem mark (hn : threshold ≤ N) (he : Even N) :
    M N ≤ 19.777197282851 * H N :=
  C89N02.M_bound hn he

theorem chen_count (hn : threshold ≤ N) (he : Even N) :
    0.635 * H N < (D12 N:ℝ) := by
  linarith only [P13.hpos (above hn),first hn he,mark hn he]

theorem logarithm :
    log ((1-0.4801611931582729)/0.4801611931582729) ≤ 0.079396910069723 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.4801611931582729) (by norm_num) 9
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00000344595 * H N < (D 0.923733713 N:ℝ) := by
  have h := balance hn he (b:=0.923733713) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) logarithm
  linarith only [h,P13.hpos (above hn),mark hn he]

theorem one_plus_1p923733713 (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu 0.923733713 N := by
  rw [← Nero.e] at hn
  exact standard hn (by norm_num) (count hn he)

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.923733713 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

#print axioms explicit_count
#print axioms mark
#print axioms chen_count
#print axioms logarithm
#print axioms count
#print axioms one_plus_1p923733713
end Article169.Chen89
