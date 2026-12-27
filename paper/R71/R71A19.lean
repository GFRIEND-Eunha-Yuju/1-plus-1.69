import R70A19

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open scoped Classical
namespace Article169.R71A19
open Finset Real Quadratic

variable {N : ℕ}

/-- The R70A19 tail certificate closes with a smaller Selberg price parameter.
The exponent and the hypotheses are unchanged. -/
theorem tail_upper_5004 (he : Even N) (hn : 4 ≤ N) (hl : 10000000 ≤ log N) :
    wedgeSum bAll N (fun _ => 1) ≤ P16.price 0.5004 (log N) * (1 * H N) := by
  rw [one_mul]
  refine (R70A19.tail_numeric he hn hl).trans
    (mul_le_mul_of_nonneg_right ?_ (P13.hpos (by omega)).le)
  rw [← le_sub_iff_add_le, P16.price, P16.price, add_sub_add_right_eq_sub, ← sub_div,
    add_sub_add_right_eq_sub]
  norm_num [bAll]

#print axioms tail_upper_5004
end Article169.R71A19
