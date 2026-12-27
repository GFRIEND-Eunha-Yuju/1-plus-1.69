import Close92

/-! Pointwise spectral residual with both one-sided errors and a second
exponent for the existence statement alone. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Frontier92
open A90N09.Coupled (pairWave)
open B90N09 (mass rank primeMass)
open Real Finset
variable {N : ℕ}

def obstruction (N : ℕ) :=
  pairWave N 4 + mass N - 4 * rank N 5

theorem evaluate (hn : threshold ≤ N) :
    obstruction N = 4 * primeMass N := by
  unfold obstruction
  linarith only [B90N09.four_six hn,Correlation92.sixth_identity hn]

theorem pinpoint (hn : threshold ≤ N) (he : Even N) :
    8 * (B b170 N:ℝ) - 2e-99 * H N ≤ obstruction N ∧
    obstruction N ≤ 8 * (B b170 N:ℝ) + 5.128e-20 * H N := by
  have hl : 2 * (B b170 N:ℝ) ≤ primeMass N + 5 * (H N / 10^100) :=
    B90N03.prime_floor hn
  rw [evaluate hn]
  constructor <;> linarith only [hl,A92N01.prime_upper N,A92N01.reverse hn he]

def baseline (N : ℕ) :=
  6.131859075239956580408 * H N + 8 * Best92.reserve N + 8 * (B90N16.spare N).card

theorem count (hn : threshold ≤ N) (he : Even N) :
    baseline N < obstruction N + 2e-99 * H N +
      8 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hs := Best92.signed hn he
  rw [P01.split b170,Nat.cast_add] at hs
  unfold baseline
  linarith only [hs,(pinpoint hn he).1]

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : obstruction N + 2e-99 * H N ≤ baseline N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [count hn he,h]

theorem log_cut :
    log ((1-0.476065624400112583983)/0.476065624400112583983) ≤ 0.095810727957874320603 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476065624400112583983) (by norm_num) 13
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count_pos (hn : threshold ≤ N) (he : Even N) :
    6.19e-18 * H N < (D 0.90863597918161658 N:ℝ) := by
  have h := Best92.chen hn he
  rw [P01.split 0.90863597918161658, Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.90863597918161658) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) log_cut
  linarith only [h,h',A90N09.refund_nn hn 0.476065624400112583983,P13.hpos (above hn)]

theorem one_plus_1p90863597918161658 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu 0.90863597918161658 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count_pos hn he)

#print axioms evaluate
#print axioms pinpoint
#print axioms count
#print axioms sufficient
#print axioms count_pos
#print axioms one_plus_1p90863597918161658
end Article169.Frontier92
