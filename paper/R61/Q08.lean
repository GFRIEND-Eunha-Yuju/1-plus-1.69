import R61.Base61

/-! A common payment ledger for the middle strip. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
open scoped Classical
namespace Article169.BQ08R61
open Finset Sift Base57
open Article169.Base61
variable {N : ℕ}

/-- The middle-strip debit is charged once per incidence, at the late-strip rate. -/
theorem midDebit_upper (hn : threshold ≤ N) :
    midDebit N ≤ (Base57.y - ordinary) * hits N := by
  unfold midDebit hits c
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  calc
    (∑ q ∈ middle N p, pay N q) ≤
        ∑ q ∈ middle N p, (Base57.y - ordinary) := by
      refine sum_le_sum fun q hq => ?_
      have hq' := hq
      simp only [middle, BQ12.strip, mem_filter] at hq'
      exact BG04.pay_le hn hq'.1.1
    _ = (Base57.y - ordinary) * ((middle N p).card : ℝ) := by
      rw [sum_const, nsmul_eq_mul]
      ring

/-- Numeric form of the same common-ledger bound. -/
theorem midDebit_upper_numeric (hn : threshold ≤ N) :
    midDebit N ≤ 0.207468 * hits N := by
  have h := midDebit_upper (N := N) hn
  have hh : 0 ≤ hits N := by
    unfold hits c
    exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  apply le_trans h
  exact mul_le_mul_of_nonneg_right (by norm_num [Base57.y, Sift.ordinary]) hh

end Article169.BQ08R61
