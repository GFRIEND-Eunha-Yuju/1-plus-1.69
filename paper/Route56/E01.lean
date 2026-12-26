import Route55.D15
import Route55.D13
import Route55.D10

/-! The first moment over late primes, with a separate upper sieve level
for each band and a single distribution error for the whole sum. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
namespace Article169.BE01
open Finset Filter Real Sift Thin Charge55

variable {N : ℕ}

/-- Exact sum of the sixteen upper factors times their reciprocal widths. -/
theorem numeric_exact :
    (∑ i ∈ range 16, (BD15.cap i : ℝ) * (BL09.width i : ℝ)) = 1.348235026303351 := by
  have h : (∑ i ∈ range 16, BD15.cap i * BL09.width i) =
      1348235026303351 / 10^15 := by decide +kernel
  have ht := congrArg (Rat.cast : ℚ → ℝ) h
  push_cast at ht
  exact ht.trans (by norm_num)

/-- Each eligible prime occurs in precisely one band. The variable levels
therefore require only one application of the distribution estimate. -/
theorem late_price (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ latePrimes N, S14.count N q) ≤
      1.348235026303351 * (T09.X N * Q11.density (small N ordinary)) +
      3 * totalErr N := by
  let D (q : ℕ) := (N : ℝ) ^ BD15.power (Tables.level N q)
  let M := T09.X N * Q11.density (small N ordinary)
  have hm : 0 ≤ M := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have ht : ∀ q ∈ G19.late N, Tables.level N q ∈ range 16 := fun _ hq =>
    mem_range.mpr ((F09.level_lt_iff hn).mpr (F18.mem_late.mp (mem_filter.mp hq).1).2.2)
  have hu : Prime55.admissible N D := fun q hq =>
    BD15.support hn (mem_range.mp (ht q hq)) (mem_filter.mpr ⟨hq,rfl⟩)
  have herr : (∑ i ∈ range 16, ∑ q ∈ J12a.band N i, excess N D q) ≤ 3 * totalErr N := by
    unfold J12a.band
    rw [sum_fiberwise_of_maps_to (g := Tables.level N) ht]
    exact Charge55.error hn he hu
  have eq := BD13.by_level hn (fun _ => 1)
  simp only [one_mul] at eq
  rw [← eq]
  refine le_trans ?_ (add_le_add le_rfl herr)
  rw [← numeric_exact, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  have hc : 0 ≤ (BD15.cap i : ℝ) := by unfold BD15.cap; positivity
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (BL09.band_numeric hn hi') hc) hm
  refine le_trans ?_ (add_le_add hb le_rfl)
  rw [Band55.count_band, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hq', hlevel⟩ := mem_filter.mp hq
  refine (Charge55.pointwise hn he hq' D).trans (add_le_add ?_ le_rfl)
  have hf : Kernel53.factor true N ordinary (D q) ≤ (BD15.cap i : ℝ) := by
    rw [show D q = (N : ℝ) ^ BD15.power i by simp only [D, hlevel]]
    exact BD15.factor hn hi' le_rfl
  have hq0 : 0 ≤ (q : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast (Prime55.facts hn hq').1.one_le)
  rw [scalar, ← mul_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf hm) hq0).trans_eq ?_
  ring

/-- Keep the unrounded ordinary density factor through the final multiplication. -/
theorem late_sharp (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ latePrimes N, S14.count N q) ≤
      17.3954034842031074535565063378698 * H N + 3 * totalErr N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hd : Q11.density (small N ordinary) ≤ 12.9023395398 * CN N / log N := by
    rw [le_div_iff₀ hl]
    have h := BD10.density_upper hn he (by norm_num [ordinary] : 0.01 ≤ ordinary)
      (by norm_num [ordinary])
    norm_num [ordinary] at h ⊢
    exact h
  have h := (mul_le_mul_of_nonneg_left hd (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (BL01.mass_le hn) (by positivity))
  refine (late_price hn he).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1.348235026303351)).trans_eq ?_
  unfold H
  ring

theorem late (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ latePrimes N, S14.count N q) ≤ 17.9 * H N + 48 * totalErr N := by
  linarith only [late_sharp hn he, P13.hpos (above hn), Band55.total_nonneg N]

theorem late_eventually : ∀ᶠ N : ℕ in atTop, Even N →
    (∑ q ∈ latePrimes N, S14.count N q) ≤ 17.395403484204 * H N := by
  filter_upwards [Ux17.bv_l1, eventually_ge_atTop threshold] with N h hn he
  change totalErr N ≤ H N / 10^149 at h
  linarith only [late_sharp hn he, h, P13.hpos (above hn)]

end Article169.BE01
