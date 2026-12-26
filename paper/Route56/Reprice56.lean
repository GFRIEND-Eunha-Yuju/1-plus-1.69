import Route55.Positive55

/-! Charge the switch once and remove its coefficient from the first singleton band. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Reprice56
open Finset Real Sift Charge55 Band55
variable {N i : ℕ}

def rate (i : ℕ) : ℝ := BD15.rate i - if i = 0 then 5.3207547 else 0

theorem rate_bounds (hi : i < 16) : 0 ≤ rate i ∧ rate i ≤ 15 := by
  by_cases h : i = 0
  · subst i
    norm_num [rate,BD15.rate,Duo55.fee,V20.debits,List.getD]
  simpa only [rate,BD15.rate,h,ite_false,sub_zero] using BD14.fee_bounds hi

theorem charged (N : ℕ) :
    (∑ i ∈ range 16, rate i * J12a.bandCount N i) =
      Duo55.singles N - 5.3207547 * J12a.bandCount N 0 := by
  simp [rate,sub_mul,sum_sub_distrib,ite_mul,Duo55.singles,BD15.rate]

theorem numeric :
    (∑ i ∈ range 16, rate i * ((BD15.cap i : ℝ) * (BL09.width i : ℝ))) =
      12.7978636971739269131053 := by
  simp only [rate,sub_mul,sum_sub_distrib,ite_mul,zero_mul,BD15.numeric_exact]
  rw [sum_ite_eq' _ 0]
  norm_num [BD15.cap,BL09.width,List.getD]

theorem scalar_cap (hn : threshold ≤ N) (he : Even N) {D f : ℝ}
    (hf : Kernel53.factor true N ordinary D ≤ f) (hf0 : 0 ≤ f) :
    scalar N D ≤ 12.902353 * H N * f := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hd := (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_left hf hd
  have h₁ := h.trans (mul_le_mul_of_nonneg_right (BD10.density hn he) hf0)
  unfold scalar
  refine (mul_le_mul_of_nonneg_left h₁ (BL01.mass_nonneg N)).trans ?_
  refine (mul_le_mul_of_nonneg_right (BL01.mass_le hn) (by positivity :
    0 ≤ 12.90234 * CN N / log N * f)).trans ?_
  have heq : 1.000001 * N / log N * (12.90234 * CN N / log N * f) =
      (1.000001 * 12.90234) * H N * f := by
    unfold H
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le) hf0

theorem band (hn : threshold ≤ N) (he : Even N) (hi : i < 16) :
    J12a.bandCount N i ≤ 12.902353 * H N * ((BD15.cap i : ℝ) * (BL09.width i : ℝ)) +
      3 * totalErr N := by
  let a (q : ℕ) := if q ∈ J12a.band N i then (N:ℝ)^(BD15.power i) else (N:ℝ)^(0.20539:ℝ)
  have ha : Prime55.admissible N a := by
    intro q hq
    unfold a
    split
    · exact BD15.support hn hi (by assumption)
    · exact Prime55.admissible_fixed hn q hq
  have hf0 : 0 ≤ (BD15.cap i : ℝ) := by unfold BD15.cap; positivity
  have hs : J12a.band N i ⊆ G19.late N := filter_subset _ _
  have herr := (sum_le_sum_of_subset_of_nonneg (f := excess N a) hs
    (fun _ _ _ => abs_nonneg _)).trans (Charge55.error hn he ha)
  have hp := P13.hpos (above hn)
  rw [count_band,← mul_assoc (12.902353 * H N)]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (BL09.band_numeric hn hi)
      (by positivity : 0 ≤ 12.902353 * H N * (BD15.cap i : ℝ))) herr)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq =>
    (Charge55.pointwise hn he (hs hq) a).trans (add_le_add ?_ le_rfl)
  have hq1 := (Prime55.facts hn (hs hq)).1.one_le
  rw [mul_one_div, show a q = (N:ℝ)^(BD15.power i) from ite_eq_left hq]
  exact div_le_div_of_nonneg_right (scalar_cap hn he (BD15.factor hn hi le_rfl) hf0)
    (sub_nonneg.mpr (by exact_mod_cast hq1))

def gap (N i : ℕ) :=
  12.902353 * H N * ((BD15.cap i : ℝ) * (BL09.width i : ℝ)) + 3 * totalErr N -
    J12a.bandCount N i

theorem upper (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N - 5.3207547 * J12a.bandCount N 0 + rate 15 * gap N 15 ≤
    165.12255507 * H N + 720 * totalErr N := by
  have h : (∑ i ∈ range 16, rate i * gap N i) ≥ rate 15 * gap N 15 :=
    single_le_sum (f := fun i => rate i * gap N i)
      (fun _ hi => mul_nonneg (rate_bounds (mem_range.mp hi)).1
        (sub_nonneg.mpr (band hn he (mem_range.mp hi)))) (by decide)
  simp only [gap,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,charged] at h
  have heq : (∑ i ∈ range 16, rate i *
      (12.902353 * H N * ((BD15.cap i : ℝ) * (BL09.width i : ℝ)))) =
      12.902353 * H N * 12.7978636971739269131053 := by
    rw [← numeric,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have herr : (∑ i ∈ range 16, rate i * (3 * totalErr N)) ≤ 720 * totalErr N := by
    have hz := total_nonneg N
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (rate_bounds (mem_range.mp hi)).2
      (by positivity : 0 ≤ 3 * totalErr N)).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    norm_num
    ring
  rw [heq] at h
  unfold gap
  linarith only [h,herr,P13.hpos (above hn)]

end Article169.Reprice56
