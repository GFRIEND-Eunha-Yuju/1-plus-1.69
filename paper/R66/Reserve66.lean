import Tail66Base
import R66A04
import R66A05
import R66A06

/-! Exact transposition of the three reserved pair prices to their observed
row counts. Each observation is charged once per unordered pair of positions. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 11000
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Tail66
open Finset Tables Book52 Sift Charge55
open private Article169.BE09.part from Route56.E09
open private Article169.R64A15.pos_term from R64A15
variable {N : ℕ}

private theorem hits (r : Row) (hr : r ∈ marked) (hs : r.sign = 1)
    (hl : r.key.length = 2) (hi : r.key.headD 0 < 100) (N : ℕ) :
    obs N r = ∑ p ∈ V20.survivors N,
      (((V20.low N (N-p)).sublistsLen 2).count r.key : ℝ) := by
  rw [obs,row_pool,V20.survivors,sum_filter]
  apply sum_congr rfl
  intro p _
  obtain ⟨ha,hb⟩ := List.mem_filter.mp hr
  rw [Article169.R64A15.pos_term hr hs, S03.plain r ha (by omega)
    (of_decide_eq_true hb).2.1 hi, Pattern.freq_eq,hl]
  rfl

private theorem amount (vs : List (List ℕ)) :
    (vs.map hold).sum = 11823903 * (vs.count [0,4]:ℤ) +
      12578616 * (vs.count [2,4]:ℤ) + 39622642 * (vs.count [4,6]:ℤ) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,ih,hold,List.count_cons,List.count_cons,List.count_cons]
    simp only [beq_iff_eq]
    split_ifs <;> push_cast <;> ring

def reserve (N : ℕ) := 1.1823903 * obs N R66A04.row04 +
    1.2578616 * obs N R66A05.row + 3.9622642 * obs N R66A06.row

theorem exact (N : ℕ) :
    reserve N = ∑ p ∈ V20.survivors N,
      (Article169.BE09.part hold 2 (V20.low N (N-p)) : ℝ) / 10^7 := by
  rw [reserve,hits _ R66A04.marked04 rfl rfl (by decide),
    hits _ R66A05.marked_row rfl rfl (by decide),hits _ R66A06.marked_row rfl rfl (by decide)]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [Article169.BE09.part,amount]
  simp only [R66A04.row04,R66A05.row,R66A06.row]
  push_cast
  ring

theorem reserved (hn : threshold ≤ N) (he : Even N) :
    0.2407337651566 * H N - 9 * totalErr N ≤ reserve N := by
  have h : 0 ≤ R66A05.cost N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := mul_le_mul_of_nonneg_right
    (show (1:ℝ) + 2/10^10000 ≤ 1.000001 by norm_num) h
  unfold reserve
  linarith only [R66A04.explicit_lower hn he,R66A05.explicit_lower hn he,
    R66A06.explicit_lower hn he,hp,h,R66A05.cost_le N,P13.hpos (above hn)]
#print axioms exact
#print axioms reserved
end Article169.Tail66

