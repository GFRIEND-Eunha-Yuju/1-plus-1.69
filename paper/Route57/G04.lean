import Route57.Base57
import Route55.D15

/-! A single progression error for the logarithmically weighted prime marks. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Article169.BG04
open Finset Sift Charge55
variable {N : ℕ}

/-- A late prime can pay at most the logarithmic width of the entire interval. -/
theorem pay_le (hn : threshold ≤ N) {q : ℕ} (hq : q ∈ G19.late N) :
    Base57.pay N q ≤ Base57.y - ordinary :=
  max_le (by norm_num [Base57.y, ordinary])
    (sub_le_sub_left (I17.late_range hn (mem_filter.mp hq).1).1 _)

/-- Retain the actual reciprocal mass in each band and charge the common error once. -/
theorem upper_sharp (hn : threshold ≤ N) (he : Even N) :
    Base57.marked N ≤ (T09.X N * Q11.density (small N ordinary)) *
      (∑ i ∈ range 16, (BD15.cap i : ℝ) *
        ∑ q ∈ J12a.band N i, Base57.pay N q / ((q:ℝ)-1)) +
      3 * (Base57.y - ordinary) * totalErr N := by
  let D (q : ℕ) := (N : ℝ) ^ BD15.power (Tables.level N q)
  let M := T09.X N * Q11.density (small N ordinary)
  have hm : 0 ≤ M := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have ht (q : ℕ) (hq : q ∈ G19.late N) : Tables.level N q ∈ range 16 :=
    mem_range.mpr ((F09.level_lt_iff hn).mpr (F18.mem_late.mp (mem_filter.mp hq).1).2.2)
  have hu : Prime55.admissible N D := fun q hq =>
    BD15.support hn (mem_range.mp (ht q hq)) (mem_filter.mpr ⟨hq,rfl⟩)
  have group (f : ℕ → ℝ) :
      (∑ i ∈ range 16, ∑ q ∈ J12a.band N i, f q) = ∑ q ∈ G19.late N, f q :=
    sum_fiberwise_of_maps_to (g := Tables.level N) ht f
  have herr : (∑ q ∈ G19.late N, Base57.pay N q * excess N D q) ≤
      3 * (Base57.y - ordinary) * totalErr N := by
    rw [mul_comm 3, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Charge55.error hn he hu)
      (by norm_num [Base57.y, ordinary]))
    rw [mul_sum]
    exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (pay_le hn hq) (abs_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl herr)
  rw [Base57.marked, ← group, ← group (fun q => Base57.pay N q * excess N D q),
    mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hq', hlevel⟩ := mem_filter.mp hq
  have hw : 0 ≤ Base57.pay N q := le_max_left _ _
  have hf : Kernel53.factor true N ordinary (D q) ≤ (BD15.cap i : ℝ) := by
    rw [show D q = (N:ℝ) ^ BD15.power i by simp only [D, hlevel]]
    exact BD15.factor hn (mem_range.mp hi) le_rfl
  have hq0 : 0 ≤ (q:ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast (Prime55.facts hn hq').1.one_le)
  refine (mul_le_mul_of_nonneg_left (Charge55.pointwise hn he hq' D) hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  rw [scalar, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf hm) hq0) hw).trans_eq ?_
  unfold M
  ring

/-- The weighted marked count with the standard three-error allowance. -/
theorem upper (hn : threshold ≤ N) (he : Even N) :
    Base57.marked N ≤ (T09.X N * Q11.density (Sift.small N Sift.ordinary)) *
      (∑ i ∈ Finset.range 16, (BD15.cap i : ℝ) *
        ∑ q ∈ J12a.band N i, Base57.pay N q / ((q:ℝ)-1)) + 3 * Charge55.totalErr N := by
  exact (upper_sharp hn he).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by norm_num [Base57.y, ordinary]) (Band55.total_nonneg N)))

end Article169.BG04

