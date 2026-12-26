import Route56.Graded56
import Route56.E12
import Route56.E15
import Route56.E02
import Route55.D13

/-! Integrating the nonuniform word prices against the sixteen affine sieve
budgets. All bands use the same distribution estimate. -/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4000000
namespace Article169.BF01
open Finset Filter Real Sift Thin Tables Charge55

variable {N : ℕ}

/-- The weighted reciprocal cost, including the zero prices on the last three bands. -/
theorem numeric :
    (∑ i ∈ range 16, BE12.rate i * (BE15.budget i : ℝ)) ≤ 4.784035046635065 := by
  have h : (∑ i ∈ range 16, (BE12.fee (BE12.bin i) : ℚ) / 70000000 * BE15.budget i) ≤
      4784035046635065 / 10^15 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  exact hr.trans (by norm_num)

private theorem by_level (hn : threshold ≤ N) (w f : ℕ → ℝ) :
    (∑ i ∈ range 16, w i * ∑ q ∈ J12a.band N i, f q) =
      ∑ q ∈ G19.late N, w (level N q) * f q := by
  simp only [J12a.band, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  have hi := (F09.level_lt_iff hn).mpr (F18.mem_late.mp (mem_filter.mp hq).1).2.2
  simp [hi]

/-- Any nonnegative schedule bounded by B pays the distribution error only once. -/
theorem weighted_budget (hn : threshold ≤ N) (he : Even N) (w : ℕ → ℝ) {B : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, w i ≤ B) :
    (∑ q ∈ latePrimes N, w (level N q) * S14.count N q) ≤
      (∑ i ∈ range 16, w i * (BE15.budget i : ℝ)) *
        (T09.X N * Q11.density (small N ordinary)) + B * (3 * totalErr N) := by
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hp : (∑ q ∈ G19.late N, w (level N q) * (BD19.multiplier N q / ((q:ℝ)-1))) ≤
      ∑ i ∈ range 16, w i * (BE15.budget i : ℝ) := by
    rw [← by_level hn w (fun q => BD19.multiplier N q / ((q:ℝ)-1))]
    exact sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (BE15.band_mass hn (mem_range.mp hi)) (hw i)
  have herr := mul_le_mul_of_nonneg_left (Charge55.error hn he (BD19.admissible hn))
    ((hw 0).trans (hb 0))
  rw [← BD13.by_level hn w]
  simp only [Band55.count_band]
  rw [by_level hn w (S14.count N)]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hp hm) herr)
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  refine (mul_le_mul_of_nonneg_left (Charge55.pointwise hn he hq (BL18.radius N))
    (hw (level N q))).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _))
  unfold scalar BD19.multiplier
  ring

/-- The ordinary density coefficient is kept at full precision until summation. -/
theorem weighted (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ latePrimes N, BE12.rate (level N q) * S14.count N q) ≤
      61.7253062672331 * H N + (561509435 / 70000000) * (3 * totalErr N) := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hd : Q11.density (small N ordinary) ≤ 12.9023395398 * CN N / log N := by
    rw [le_div_iff₀ hl]
    have h := BD10.density_upper hn he (by norm_num [ordinary] : 0.01 ≤ ordinary)
      (by norm_num [ordinary])
    norm_num [ordinary] at h ⊢
    exact h
  have hm := (mul_le_mul_of_nonneg_left hd (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (BL01.mass_le hn) (by positivity))
  refine (weighted_budget hn he BE12.rate BE12.rate_nonneg BE12.rate_le).trans
    (add_le_add ?_ le_rfl)
  refine (mul_le_mul numeric hm
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le) (by norm_num)).trans ?_
  calc
    _ = (4.784035046635065 * 1.000001 * 12.9023395398) * H N := by unfold H; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

/-- The high sector is shared by the word sum and the off-diagonal count. -/
theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤
      206.3016662672332 * H N + 42.064709 * totalErr N := by
  linarith only [BE12.weighted hn, weighted hn he, BE02.high_upper_sharp hn he,
    Band55.total_nonneg N, P13.hpos (above hn)]

theorem joint_sharp (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 206.301666267234 * H N := by
  linarith only [joint_error hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem joint (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 225 * H N :=
  (joint_sharp hn he hb).trans (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

theorem joint_eventually : ∀ᶠ N : ℕ in atTop, Even N →
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 206.301666267234 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact joint_sharp hn he hb

end Article169.BF01
