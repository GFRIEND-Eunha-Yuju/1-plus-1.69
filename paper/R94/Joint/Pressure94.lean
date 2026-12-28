import Deviation94
import A94N11

/-! The lower sieve tested on the nonprime remainder set. The rebate
is an exact sum of the amounts saved by switching or dropping a row. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Pressure94
open Real Finset Annulus94
open Clip94 (score kept)
open Deviation94 (extra)
open Extent94 (box)
variable {N : ℕ}

def rebate (N : ℕ) :=
  kept N (small N) (tall N) - ∑ r ∈ small N, score N (tall N) false r
def lowerCost (N : ℕ) := cost N false (box N)
def testCost (N : ℕ) := ∑ x ∈ reject N (box N), B90N03.test N x

theorem rebate_nn (N : ℕ) : 0 ≤ rebate N := by
  refine sub_nonneg.mpr (sum_le_sum fun r _ ↦ ?_)
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem sandwich (hn : threshold ≤ N) :
    lowerCost N ≤ testCost N ∧ testCost N ≤ cost N true (box N) := by
  exact ⟨sum_le_sum fun x hx ↦ (test_bounds hn (mem_filter.mp hx).1).1,
         sum_le_sum fun x hx ↦ (test_bounds hn (mem_filter.mp hx).1).2⟩

theorem floor (hn : threshold ≤ N) (he : Even N) :
    5.545177444478562474491 * (CN N / log N) ≤ price N false := by
  simp only [price,Bool.false_eq_true,ite_false]
  rw [le_sub_iff_add_le]
  exact le_trans (le_of_eq (by ring)) (A94N11.lower_mass hn he)

theorem pressure (hn : threshold ≤ N) (he : Even N) :
    6.94645628288711175009 * H N + extra N + rebate N <
      (D b170 N:ℝ) + lowerCost N := by
  have b := Cover94.bound hn he
  unfold Cover94.harvest at b
  have hs : ∑ r ∈ small N, score N (tall N) false r =
      price N false * (box N).card - lowerCost N :=
    Clip94.sum_score N (small N) (tall N) false
  unfold extra rebate
  linarith only [b,hs,Deviation94.scale hn,
    mul_le_mul_of_nonneg_right (floor hn he) (Nat.cast_nonneg (α:=ℝ) (box N).card),
    P13.hpos (above hn)]

def limit (N : ℕ) := 6.94645284362911175009 * H N + extra N + rebate N

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : lowerCost N ≤ limit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold limit at h
  linarith only [pressure hn he,h]

theorem by_test (hn : threshold ≤ N) (he : Even N)
    (h : testCost N ≤ 6.94645284362911175009 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply point hn he
  unfold limit
  linarith only [(sandwich hn).1,h,Deviation94.extra_nn N,rebate_nn N]

#print axioms pressure
#print axioms point
#print axioms by_test
end Article169.Pressure94
