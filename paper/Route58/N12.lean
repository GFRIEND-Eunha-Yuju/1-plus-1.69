import Route58.Base58
import Route57.G12
import Route57.G14

/-! Joint upper bounds retaining the refund on the eight charged bands. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.BN12
open Finset Real Sift Thin Tables Charge55

variable {N i : ℕ}

theorem finite_numeric :
    (∑ i ∈ range 16, BG12.rate i * (Ux14.price i * BL14.cap i)) ≤ 409.242296901806 := by
  norm_num [sum_range_succ, BG12.rate, BG12.fee, BG12.bin, Ux14.price, BL14.cap, List.getD]

/-- The finite sieve bound needs no distribution hypothesis. -/
theorem finite_joint (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) + BG12.credit N ≤ 829.154612902 * H N := by
  have h := (BE14.weighted_moment hn he BG12.rate (fun i _ => BG12.rate_nonneg i)).trans
    (mul_le_mul_of_nonneg_right finite_numeric (P13.hpos (above hn)).le)
  linarith only [BG12.weighted hn, h, BG14.high_upper hn he, P13.hpos (above hn)]

/-- The first eight reciprocal bounds from BL14, expressed as rationals. -/
private def width (i : ℕ) : ℚ :=
  (([18768216303608, 12935602121407, 11824782767035, 5953064949425,
     6113958140351, 9426125485615, 9708045329723, 6102470183780] : List ℕ).getD i 0 : ℚ) / 10^14

/-- Integrating the affine bound incurs no signed-intercept error on these bands. -/
def cost (i : ℕ) : ℚ :=
  BE15.offset i * width i +
    BE15.slope i * (edges.getD (i+1) 0 - edges.getD i 0 + 1/10^12)

theorem band (hn : threshold ≤ N) (hi : i < 8) :
    (∑ q ∈ J12a.band N i, BD19.multiplier N q / ((q:ℝ)-1)) ≤ (cost i : ℝ) := by
  have hi' : i < 16 := by omega
  have hc : ∀ j ∈ range 8, 0 ≤ BE15.offset j ∧ 0 ≤ BE15.slope j := by decide +kernel
  obtain ⟨ho,hs⟩ := hc i (mem_range.mpr hi)
  have hw : (width i : ℝ) = BL14.cap i := by
    interval_cases i <;> norm_num [width, BL14.cap, List.getD]
  refine le_trans (b := ∑ q ∈ J12a.band N i, ((BE15.offset i:ℝ) * (1/((q:ℝ)-1)) +
    (BE15.slope i:ℝ) * ((log q/log N)/((q:ℝ)-1)))) ?_ ?_
  · refine sum_le_sum fun q hq => ?_
    have hp := (Prime55.facts hn (mem_filter.mp hq).1).1.one_le
    exact (div_le_div_of_nonneg_right (BE15.factor hn hi' hq)
      (sub_nonneg.mpr (by exact_mod_cast hp) : 0 ≤ (q:ℝ)-1)).trans_eq (by ring)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  unfold cost
  push_cast
  rw [hw]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (BL14.band_mass hn hi').le (by exact_mod_cast ho))
    (mul_le_mul_of_nonneg_left (BE15.moment hn hi') (by exact_mod_cast hs))

theorem numeric : (∑ i ∈ range 8, BG12.rate i * (cost i : ℝ)) ≤ 4.104560874193 := by
  have h : (∑ i ∈ range 8, (BG12.fee (BG12.bin i) : ℚ) / 10000000 * cost i) ≤
      4104560874193 / 10^12 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  exact hr.trans (by norm_num)

/-- Truncation is exact even for a signed integrand. -/
theorem truncate (N : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range 8, BG12.rate i * ∑ q ∈ J12a.band N i, f q) =
      ∑ q ∈ G19.late N, BG12.rate (level N q) * f q := by
  simp only [J12a.band, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : level N q < 8
  · simp [h]
  · simp [h, BG12.rate_zero (le_of_not_gt h)]

theorem integrated (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, BG12.rate (level N q) * (BD19.multiplier N q / ((q:ℝ)-1))) ≤
      4.104560874193 := by
  rw [← truncate N (fun q => BD19.multiplier N q / ((q:ℝ)-1))]
  exact (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (band hn (mem_range.mp hi)) (BG12.rate_nonneg i)).trans numeric

/-- Charge the common distribution error once across all eight bands. -/
theorem budget (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ latePrimes N, BG12.rate (level N q) * S14.count N q) ≤
      52.95849101906 * H N + 24.355797 * totalErr N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hd := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num [ordinary] : 0.01 ≤ ordinary) (by norm_num [ordinary]))
  have hm := (mul_le_mul_of_nonneg_left hd (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (BL01.mass_le hn) ((positive_density he ordinary).le.trans hd))
  have hs := mul_le_mul (integrated hn) hm
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le) (by norm_num)
  have ht := mul_le_mul_of_nonneg_right
    (show 4.104560874193 * 1.000001 * (1.12291902 / ordinary) ≤ 52.95849101906 by
      norm_num [ordinary]) (P13.hpos (above hn)).le
  have herr := mul_le_mul_of_nonneg_left (Charge55.error hn he (BD19.admissible hn))
    ((BG12.rate_nonneg 0).trans (BG12.rate_le 0))
  refine le_trans ?_ (add_le_add (hs.trans (le_trans (le_of_eq ?_) ht))
    (herr.trans_eq (by ring)))
  · rw [← sum_subset (show G19.late N ⊆ latePrimes N from filter_subset _ _)
      (fun q hq h => by rw [Prime55.count_zero h hq, mul_zero]), sum_mul, mul_sum,
      ← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    refine (mul_le_mul_of_nonneg_left (Charge55.pointwise hn he hq (BL18.radius N))
      (BG12.rate_nonneg _)).trans ?_
    rw [mul_add]
    refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right (BG12.rate_le _) (abs_nonneg _))
    unfold scalar BD19.multiplier
    ring
  · unfold H
    ring

theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) + BG12.credit N ≤
      197.534851019061 * H N + 42.355815 * totalErr N := by
  linarith only [BG12.weighted hn, budget hn he, BE02.high_upper_sharp hn he, P13.hpos (above hn)]

theorem joint_sharp (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) + BG12.credit N ≤ 197.534851019062 * H N := by
  linarith only [joint_error hn he, Band55.small_error hn hb, P13.hpos (above hn)]

end Article169.BN12
