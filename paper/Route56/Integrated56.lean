import Route56.Reprice56
import Route56.E15
import Route56.E03
import Route56.E04
import Route56.E05
import Route56.E07
import Route56.E01

/-! Integrate the cost of a band before assigning it to the two different ledgers. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.Integrated56
open Finset Real Sift Charge55 Band55 Reprice56 Filter
variable {N i : ℕ}

theorem root (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    12.89544895 * H N < Book52.sift N ordinary := by
  have ht := Pair54.numeric hn he hb le_rfl (by norm_num [ordinary,shifted] : ordinary ≤ shifted)
    (BE03.density hn he) (BE05.factor hn) (by norm_num) (by norm_num)
  linarith only [ht,P13.hpos (above hn)]

theorem ordinary_count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    12.89544895 * H N < ((V20.survivors N).card:ℝ) := by
  rw [← J11a.rough_eq hn]
  exact root hn he hb

theorem price (hn : threshold ≤ N) (he : Even N) (hi : i < 16) :
    J12a.bandCount N i ≤ (T09.X N * Q11.density (small N ordinary)) * (BE15.budget i:ℝ)
      + 3 * totalErr N := by
  have hs : J12a.band N i ⊆ G19.late N := filter_subset _ _
  have herr := (sum_le_sum_of_subset_of_nonneg (f := excess N (BL18.radius N)) hs
    (fun _ _ _ => abs_nonneg _)).trans (Charge55.error hn he (BD19.admissible hn))
  have hp := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [count_band]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (BE15.band_mass hn hi) hp) herr)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq =>
    (Charge55.pointwise hn he (hs hq) (BL18.radius N)).trans (add_le_add ?_ le_rfl)
  unfold scalar
  exact le_of_eq (by ring)

theorem product (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N ordinary) ≤ 12.902353 * H N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  refine (mul_le_mul (BL01.mass_le hn) (BD10.density hn he)
    (positive_density he ordinary).le (by positivity)).trans ?_
  rw [show 1.000001 * (N:ℝ) / log N * (12.90234 * CN N / log N) =
    (1.000001 * 12.90234) * H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

theorem budget (hn : threshold ≤ N) (he : Even N) (w : ℕ → ℝ) {b : ℝ} (hb0 : 0 ≤ b)
    (hw : ∀ i < 16, 0 ≤ w i ∧ w i ≤ 15)
    (hnum : (∑ i ∈ range 16, w i * (BE15.budget i:ℝ)) ≤ b) :
    (∑ i ∈ range 16, w i * J12a.bandCount N i) ≤
      12.902353 * H N * b + 720 * totalErr N := by
  have h : (∑ i ∈ range 16, (45 : ℝ) * totalErr N) = 720 * totalErr N := by
    rw [sum_const, card_range, nsmul_eq_mul]
    norm_num
    ring
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (add_le_add ((mul_le_mul_of_nonneg_left hnum hm).trans
    (mul_le_mul_of_nonneg_right (product hn he) hb0)) h.le)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨h0,h15⟩ := hw i (mem_range.mp hi)
  refine (mul_le_mul_of_nonneg_left (price hn he (mem_range.mp hi)) h0).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq (by ring)) ?_
  have hz := total_nonneg N
  exact (mul_le_mul_of_nonneg_right h15 (by positivity : 0 ≤ 3 * totalErr N)).trans_eq (by ring)

theorem corrected (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N - 5.3207547 * J12a.bandCount N 0 ≤
    163.58618885 * H N + 720 * totalErr N := by
  have h : (∑ i ∈ range 16, ((Duo55.fee i : ℚ) / 10^7 -
      (if i = 0 then 53207547/10^7 else 0)) * BE15.budget i) ≤
      12678787259 / 10^9 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  have hw : (∑ i ∈ range 16, rate i * (BE15.budget i:ℝ)) ≤ 12.678787259 := by
    unfold rate BD15.rate
    norm_num [apply_ite (Rat.cast : ℚ → ℝ)] at hr ⊢
    exact hr
  rw [← charged]
  refine (budget hn he rate (by norm_num) (fun _ h => rate_bounds h) hw).trans (add_le_add ?_ le_rfl)
  linarith only [P13.hpos (above hn)]

theorem uniform_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    40.21109649 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  refine lt_of_lt_of_le ?_ (BD04.ledger hn fun _ hp => Positive55.point hp)
  linarith only [ordinary_count hn he hb, BE15.singles hn he hb,
    BE07.explicit_error hn he, small_error hn hb, P13.hpos (above hn)]

end Article169.Integrated56
