import Route55.Band55
import Route55.D19
import Route55.D14

/-! Price each prime at its own level before summing the sixteen bands. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Single55
open Finset Real Sift Thin Charge55 Band55 Duo55
variable {N i : ℕ}

theorem cost :
    (∑ i ∈ range 16, ((Duo55.fee i : ℝ) / 10^7) * ((BL09.width i : ℝ) * (BD19.cap i : ℝ))) =
      13.8971752152010453746512 := by
  norm_num [sum_range_succ,Duo55.fee,V20.debits,BL09.width,BD19.cap,List.getD]

theorem variable_band (hn : threshold ≤ N) (he : Even N) (hi : i < 16) :
    J12a.bandCount N i ≤ (12.92002 * H N * (BD19.cap i : ℝ)) * (BL09.width i : ℝ) +
      3 * totalErr N := by
  have hf0 : 0 ≤ (BD19.cap i : ℝ) := by unfold BD19.cap; positivity
  have hs : J12a.band N i ⊆ G19.late N := filter_subset _ _
  have herr := (sum_le_sum_of_subset_of_nonneg (f := excess N (BL18.radius N)) hs
    (fun _ _ _ => abs_nonneg _)).trans (Charge55.error hn he (BD19.admissible hn))
  have hp := P13.hpos (above hn)
  rw [count_band]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (BL09.band_numeric hn hi)
      (by positivity : 0 ≤ 12.92002 * H N * (BD19.cap i : ℝ))) herr)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq =>
    (Charge55.pointwise hn he (hs hq) (BL18.radius N)).trans (add_le_add ?_ le_rfl)
  have hq1 := (Prime55.facts hn (hs hq)).1.one_le
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (price_cap hn he (BD19.factor_band hn hi hq) hf0)
    (sub_nonneg.mpr (by exact_mod_cast hq1))

theorem bound (hn : threshold ≤ N) (he : Even N) :
    singles N ≤ 12.92002 * H N * 13.8971752152010453746512 + 720 * totalErr N := by
  rw [← cost, singles]
  have h : (∑ i ∈ range 16, (45 : ℝ) * totalErr N) = 720 * totalErr N := by
    rw [sum_const, card_range, nsmul_eq_mul]
    norm_num
    ring
  rw [← h, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨h0,h15⟩ := BD14.fee_bounds (mem_range.mp hi)
  refine (mul_le_mul_of_nonneg_left (variable_band hn he (mem_range.mp hi)) h0).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq (by ring)) ?_
  have hz := total_nonneg N
  exact (mul_le_mul_of_nonneg_right h15 (by positivity : 0 ≤ 3 * totalErr N)).trans_eq (by ring)

end Article169.Single55
