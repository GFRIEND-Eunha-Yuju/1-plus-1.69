import Route55.Duo55
import Route55.L09

/-! Exact evaluation of the singleton fees against the certified band widths. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace Article169.BD14
open Finset

def F (i : ℕ) : ℝ :=
  if i < 1 then 1.01 else if i < 5 then 1.05 else if i < 12 then 1.19 else 1.52

theorem fee_bounds {i : ℕ} (_hi : i < 16) :
    0 ≤ (Duo55.fee i : ℝ) / 10^7 ∧ (Duo55.fee i : ℝ) / 10^7 ≤ 15 := by
  have h := V20.debit_bounds i
  simpa only [Duo55.fee,Int.cast_natCast,V20.debit] using
    And.intro h.1 (h.2.trans (by norm_num : (14.8301887:ℝ) ≤ 15))

/-- The four coefficients are exact sums over consecutive bands. -/
theorem grouped (a b c d : ℝ) :
    (∑ i ∈ range 16, ((Duo55.fee i : ℝ) / 10^7) * ((BL09.width i : ℝ) *
      (if i < 1 then a else if i < 5 then b else if i < 12 then c else d))) =
      2.7833619077443468 * a + 4.8264004434641684 * b +
      4.0737919295567000 * c + 1.3209170802256844 * d := by
  norm_num [sum_range_succ,Duo55.fee,V20.debits,BL09.width,List.getD]
  ring

theorem numeric_exact :
    (∑ i ∈ range 16, ((Duo55.fee i : ℝ) / 10^7) * ((BL09.width i : ℝ) * F i)) =
      14.734522350574680376 := by
  unfold F
  rw [grouped]
  norm_num

theorem numeric_upper :
    (∑ i ∈ range 16, ((Duo55.fee i : ℝ) / 10^7) * ((BL09.width i : ℝ) * F i)) ≤
      14.735 := by
  rw [numeric_exact]
  norm_num

theorem not_numeric :
    ¬ (∑ i ∈ range 16, ((Duo55.fee i : ℝ) / 10^7) * ((BL09.width i : ℝ) * F i)) ≤
      14.64 := by
  rw [numeric_exact]
  norm_num

/-- With the other three multipliers fixed, this characterizes the entire
allowable range of the second multiplier for the stated budget. -/
theorem second_iff (b : ℝ) :
    (∑ i ∈ range 16, ((Duo55.fee i : ℝ) / 10^7) * ((BL09.width i : ℝ) *
      (if i < 1 then 1.01 else if i < 5 then b else if i < 12 then 1.19 else 1.52))) ≤
      14.64 ↔ b ≤ (14.64 - 2.7833619077443468 * 1.01 -
        4.0737919295567000 * 1.19 - 1.3209170802256844 * 1.52) / 4.8264004434641684 := by
  rw [grouped,le_div_iff₀ (by norm_num)]
  constructor <;> intro h <;> linarith only [h]

theorem numeric_of_second {b : ℝ} (hb : b ≤ 1.03041555) :
    (∑ i ∈ range 16, ((Duo55.fee i : ℝ) / 10^7) * ((BL09.width i : ℝ) *
      (if i < 1 then 1.01 else if i < 5 then b else if i < 12 then 1.19 else 1.52))) ≤
      14.64 :=
  (second_iff b).mpr (hb.trans (by norm_num))

end Article169.BD14
