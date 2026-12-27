import Move90
import Mix90
import E90N01
import E90N02

/-! Combine the two disjoint configurations. In the central one no
factor is marked and two units are owed. In the wing one is owed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.New90
open Finset Real
open A90N18 (core wing Y)
open Mix90 (returned)
variable {N : ℕ}

theorem wing_cap (hn : threshold ≤ N) (he : Even N) :
    ((wing N Y).card:ℝ) ≤
      (8.000033196 * 0.6598996726923891996726917293 + 1/10^99) * H N :=
  Move90.wing_bound hn he E90N01.cover (E90N01.region_count hn)

theorem core_cap (hn : threshold ≤ N) (he : Even N) :
    ((core N Y).card:ℝ) ≤
      (8.000033196 * 0.002210369061007841 + 1/10^99) * H N :=
  Move90.core_bound hn he E90N02.cover (E90N02.region_count hn)

def surplus (N : ℕ) :=
  (8.000033196 * (0.6598996726923891996726917293 + 2 * 0.002210369061007841)
    + 3/10^99) * H N - (((wing N Y).card:ℝ) + 2 * (core N Y).card)

theorem surplus_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ surplus N := by
  unfold surplus
  linarith only [wing_cap hn he,core_cap hn he]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.727331027568923830817 * H N + (surplus N +
      (returned N - 0.00613578837787411 * H N)) / 2 < (D12 N:ℝ) := by
  unfold surplus
  linarith only [A90N18.joint_lower hn he,Mix90.combined hn he,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.727331027568923830817 * H N < (D12 N:ℝ) := by
  have hr : 0.00613578837787411 * H N ≤ returned N := le_max_left _ _
  linarith only [signed hn he,surplus_nn hn he,hr]

theorem log_cut :
    log ((1-0.4772867499883941784)/0.4772867499883941784) ≤ 0.0909155712846943237 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.4772867499883941784) (by norm_num) 9
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00000343925806487 * H N < (D 0.91309479906583 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.91309479906583, Nat.cast_add] at h
  have h' := Fine89.excluded hn he (b:=0.91309479906583) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.91309479906583 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p91309479906583 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.91309479906583 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms wing_cap
#print axioms core_cap
#print axioms signed
#print axioms chen
#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p91309479906583
end Article169.New90
