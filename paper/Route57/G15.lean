import Route57.Base57
import Route57.G03
import Route57.G01

/-! Logarithmically weighted singleton charges using the upper sieve secants.
The product of a declining payment and a rising secant is concave. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.BG15
open Finset Real Sift Tables Base57 Charge55
open BD19 (multiplier)
open BE15 (slope offset)

variable {N i q : ℕ}

private def spanQ (i : ℕ) : ℚ := edges.getD (i+1) 0 - edges.getD i 0

-- The tangent is centered at the ratio of nominal first and zeroth moments.
private def center (i : ℕ) : ℚ := spanQ i / BL09.width i
private def intercept (i : ℕ) : ℚ := 0.2945 * offset i + slope i * center i ^ 2
private def decay (i : ℕ) : ℚ := offset i + slope i * (2 * center i - 0.2945)
private def low (i : ℕ) : ℚ := spanQ i - 1/10^10

/-- Price of the whole band, including the lower first-moment allowance. -/
def budget (i : ℕ) : ℚ := intercept i * BL09.width i - decay i * low i

private theorem signs : ∀ i ∈ range 16,
    0 ≤ slope i ∧ 0 ≤ intercept i ∧ 0 ≤ decay i := by
  decide +kernel

theorem numeric : (∑ i ∈ range 16, budget i) ≤ (0.1570966521 : ℚ) := by
  decide +kernel

private theorem payment (hn : threshold ≤ N) (hq : q ∈ G19.late N) :
    pay N q = 0.2945 - log q / log N ∧ pay N q ≤ 0.207468 := by
  obtain ⟨hl,hu⟩ := I17.late_range hn (mem_filter.mp hq).1
  unfold pay y V04.size
  rw [max_eq_right (sub_nonneg.mpr hu.le)]
  unfold ordinary at hl
  exact ⟨rfl, by linarith only [hl]⟩

/-- The slack in the tangent is the slope times a square. -/
private theorem tangent (hi : i < 16) (x : ℝ) :
    (0.2945 - x) * ((offset i:ℝ) + (slope i:ℝ) * x) ≤
      (intercept i:ℝ) - (decay i:ℝ) * x := by
  have hs : (0:ℝ) ≤ slope i := by exact_mod_cast (signs i (mem_range.mpr hi)).1
  unfold intercept decay
  push_cast
  rw [← sub_nonneg]
  exact (mul_nonneg hs (sq_nonneg (x - (center i:ℝ)))).trans_eq (by ring)

theorem pointwise (hn : threshold ≤ N) (hi : i < 16) (hq : q ∈ J12a.band N i) :
    pay N q * (multiplier N q / ((q:ℝ)-1)) ≤
      (intercept i:ℝ) * (1 / ((q:ℝ)-1)) -
        (decay i:ℝ) * ((log q / log N) / ((q:ℝ)-1)) := by
  have hq' := (mem_filter.mp hq).1
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (Prime55.facts hn hq').1.one_le
  have h := mul_le_mul_of_nonneg_left (BE15.factor hn hi hq)
    (show 0 ≤ pay N q from le_max_left _ _)
  have hp := (payment hn hq').1
  have h' : pay N q * multiplier N q ≤ (intercept i:ℝ) - (decay i:ℝ) * (log q / log N) := by
    refine h.trans ?_
    rw [hp]
    exact tangent hi _
  rw [← mul_div_assoc, mul_one_div, ← mul_div_assoc, ← sub_div]
  exact div_le_div_of_nonneg_right h' (sub_nonneg.mpr hq1)

/-- Apply the first moment in the decreasing direction on the entire label. -/
private theorem integrated_of_lower (hn : threshold ≤ N) {i : ℕ} (hi : i < 16)
    (hl : (low i:ℝ) ≤ ∑ q ∈ J12a.band N i, (log q/log N) / ((q:ℝ)-1)) :
    (∑ q ∈ J12a.band N i, pay N q * (multiplier N q / ((q:ℝ)-1))) ≤ (budget i:ℝ) := by
  obtain ⟨_,ha,hb⟩ := signs i (mem_range.mpr hi)
  refine (sum_le_sum fun _ hq => pointwise hn hi hq).trans ?_
  rw [sum_sub_distrib,← mul_sum,← mul_sum,budget]
  push_cast
  exact sub_le_sub (mul_le_mul_of_nonneg_left (BL09.band_numeric hn hi) (by exact_mod_cast ha))
    (mul_le_mul_of_nonneg_left hl (by exact_mod_cast hb))


/-- Integrated logarithmic payment on one band, with its actual prime-dependent level. -/
theorem integrated (hn : threshold ≤ N) {i : ℕ} (hi : i < 16) :
    (∑ q ∈ J12a.band N i, Base57.pay N q *
      (BD19.multiplier N q / ((q:ℝ)-1))) ≤ (budget i:ℝ) := by
  refine integrated_of_lower hn hi ?_
  unfold low spanQ
  push_cast
  exact BG03.lower hn hi

theorem budget_sum : (∑ i ∈ range 16, (budget i:ℝ)) ≤ 0.1570966521 := by
  have h := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at h
  exact h.trans (by norm_num)

private theorem level_lt {q : ℕ} (hn : threshold ≤ N) (hq : q ∈ G19.late N) : level N q < 16 :=
  (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
    (F18.mem_late.mp (mem_filter.mp hq).1).2.2

theorem prime_mass (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, pay N q * (multiplier N q / ((q:ℝ)-1))) ≤ 0.1570966521 := by
  rw [← sum_fiberwise_of_maps_to (s := G19.late N) (t := range 16) (g := level N)
    (fun _ hq => mem_range.mpr (level_lt hn hq))]
  exact (sum_le_sum fun _ hi => integrated hn (mem_range.mp hi)).trans budget_sum

/-- The density factor is common to all sixteen levels. -/
theorem main_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ G19.late N, pay N q *
      (Charge55.scalar N (BL18.radius N q) / ((q:ℝ)-1))) ≤
      0.1570966521 * (T09.X N * Q11.density (small N ordinary)) := by
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (prime_mass hn) hm)
  rw [sum_mul]
  refine sum_le_sum fun q _ => le_of_eq ?_
  unfold Charge55.scalar multiplier
  ring

/-- The payment is at most 0.207468, so a single error bound controls all labels. -/
theorem marked_upper (hn : threshold ≤ N) (he : Even N) :
    Base57.marked N ≤ 0.1570966521 * (T09.X N * Q11.density (small N ordinary)) +
      0.622404 * totalErr N := by
  have herr : (∑ q ∈ G19.late N, pay N q * excess N (BL18.radius N) q) ≤
      0.622404 * totalErr N := by
    have h := mul_le_mul_of_nonneg_left (Charge55.error hn he (BD19.admissible hn))
      (by norm_num : (0:ℝ) ≤ 0.207468)
    rw [mul_sum] at h
    refine le_trans (sum_le_sum fun q hq => ?_) (h.trans_eq (by ring))
    exact mul_le_mul_of_nonneg_right (payment hn hq).2 (abs_nonneg _)
  refine le_trans ?_ (add_le_add (main_upper hn he) herr)
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (Charge55.pointwise hn he hq _) (BG01.pay_nonneg _ _)

theorem explicit_error (hn : threshold ≤ N) (he : Even N) :
    Base57.marked N ≤ 2.026916461 * H N + 0.622404 * totalErr N := by
  refine (marked_upper hn he).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left (Integrated56.product hn he)
    (by norm_num : (0:ℝ) ≤ 0.1570966521)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

theorem bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Base57.marked N < 2.026916462 * H N := by
  linarith only [explicit_error hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.26847345 * H N < Base57.total N := by
  rw [BG01.transpose hn]
  linarith only [Integrated56.ordinary_count hn he hb, bound hn he hb, P13.hpos (above hn)]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → 0.26847345 * H N < Base57.total N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact lower hn he hb

end Article169.BG15
