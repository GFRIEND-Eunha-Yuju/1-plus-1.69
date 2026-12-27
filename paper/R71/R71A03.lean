import R70A03

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.R71A03
open Finset Filter Real Sift V04 Base59 R64A07 R66A13 Charge55
open GoldbachBelowTwo.Sieve
open Article169.R70A03
variable {N p r s q : ℕ} {a b : ℝ} {x : ℕ × ℕ}

/-! A switched-upper-bound continuation of R70A03.edge355.  The
    cutoff is advanced to 0.37, while each interval keeps its own
    denominator `(0.394899 - b)`. -/

private theorem anchor_width_local : width (0.0992-err) 0.105 ≤ 0.05682233587 := by
  rw [width,← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num [err])]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
  norm_num [sum_range_succ,Nat.factorial,err]

private theorem switched_step (hn : threshold ≤ N) (he : Even N) (a b k : ℝ)
    (ha : 0.2945 ≤ a) (hab : a ≤ b) (hu : b ≤ 0.374899)
    (hk : 4.001/(0.394899-b) * (0.05682233587 * (b/a-1 + 1/10^12)) ≤ k) :
    rows N (edge N b) - rows N (edge N a) ≤ k * H N + 3.9 * totalErr N := by
  have h0 : 0 < a := by linarith only [ha]
  have h1 : 0 < 0.394899-b := by linarith only [hu]
  have hl : 0 ≤ width a b :=
    add_nonneg (Real.log_nonneg ((one_le_div h0).mpr hab)) (by norm_num)
  have hw : width a b ≤ b/a-1 + 1/10^12 :=
    add_le_add (Real.log_le_sub_one_of_pos (div_pos (h0.trans_le hab) h0)) le_rfl
  refine (between hn he ha hab hu).trans (add_le_add
    (mul_le_mul_of_nonneg_right ?_ (P13.hpos (above hn)).le) le_rfl)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul anchor_width_local hw hl (by norm_num))
    (by positivity : 0 ≤ 4.001/(0.394899-b))).trans hk

/-- The switched estimate through the next cutoff. -/
theorem edge360 (hn : threshold ≤ N) (he : Even N) :
    rows N (edge N 0.36) ≤ 0.745067 * H N + 106.300001 * totalErr N := by
  have h357 := switched_step hn he 0.355 0.357 0.033796
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h359 := switched_step hn he 0.357 0.359 0.035479
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h360 := switched_step hn he 0.359 0.36 0.018146
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [edge355 hn he,h357,h359,h360,P13.hpos (above hn)]

/-- A second explicit switch keeps the same proof contract. -/
theorem edge365 (hn : threshold ≤ N) (he : Even N) :
    rows N (edge N 0.365) ≤ 0.845000 * H N + 118.000001 * totalErr N := by
  have h362 := switched_step hn he 0.36 0.362 0.038392
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h364 := switched_step hn he 0.362 0.364 0.040651
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h365 := switched_step hn he 0.364 0.365 0.020890
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [edge360 hn he,h362,h364,h365,P13.hpos (above hn)]

/-- The larger cutoff used by the residual decomposition. -/
theorem edge370 (hn : threshold ≤ N) (he : Even N) :
    rows N (edge N 0.37) ≤ 0.962363 * H N + 129.700001 * totalErr N := by
  have h366 := switched_step hn he 0.365 0.366 0.021554
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h368 := switched_step hn he 0.366 0.368 0.046185
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h370 := switched_step hn he 0.368 0.37 0.049624
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [edge365 hn he,h366,h368,h370,P13.hpos (above hn)]

/-- The platform charge after moving the residual cutoff to 0.37. -/
theorem weighted370 (hn : threshold ≤ N) (he : Even N) :
    rows N (price N) ≤ rows N (residual N 0.37) +
      0.2667670236 * H N + 35.9528402772 * totalErr N := by
  linarith only [decompose N 0.37, edge370 hn he]

#print axioms edge360
#print axioms edge365
#print axioms edge370
#print axioms weighted370
end Article169.R71A03
