import Strong66
import R71A16
import R71A20

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.R72A02
open Finset Filter Real Sift Charge55
open Article169.Bonferroni
variable {N : ℕ}

/-- The coefficient certified by Strong66 before the target margin is added. -/
def currentCoefficient : ℝ := 63.549675117915

/-- The coefficient required by `Joint.Pooled N 1.699998`. -/
def targetCoefficient : ℝ := R - 18 * 1.699998

/-- Exact missing mass, relative to the rounded Strong66 coefficient. -/
def targetGap : ℝ := targetCoefficient - currentCoefficient

/-- The global constant used by the root ledger. -/
theorem trace_R : R =
    66042479488916429880849833 / 700000000000000000000000 := by
  rfl

/-- The normalizing mass is exactly `C_N N * N / log(N)^2`. -/
theorem trace_H : H N = CN N * N / (Real.log N)^2 := by
  rfl

/-- The residual in Peak66 is the sharp bill after the two displayed credits. -/
theorem trace_pending : Peak66.pending N =
    Sharp54.bill N - 5.3207547 * Third58.refund N -
      232.190749692 * (H N / Real.log N) := by
  rfl

/-- The explicit eventual threshold is the seventh tower step. -/
theorem trace_threshold : threshold = E 7 14000 := by
  rfl

/-- `totalErr` is the absolute discrepancy mass over the wide slice. -/
theorem trace_totalErr : Charge55.totalErr N =
    ∑ m ∈ Wider51.slice N, |Ux17.E N m| := by
  rfl

/-- The target coefficient is strictly larger than the current Strong66 coefficient. -/
theorem target_gap_pos : 0 < targetGap := by
  norm_num [targetGap, targetCoefficient, currentCoefficient, R]

/-- Numerical trace of the target coefficient. -/
theorem target_coefficient_bounds :
    63.7464352698806 < targetCoefficient ∧
      targetCoefficient < 63.7464352698807 := by
  norm_num [targetCoefficient, R]

/-- The existing Strong66 theorem gives a positive Bonferroni witness. -/
theorem current_bonferroni_positive
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    ∃ k, 0 < Bonferroni.lower N ordinary k (Joint.combined N) := by
  rcases Strong66.pooled hn he hb with ⟨k, hk⟩
  change (R - 18 * 1.710929119554) * H N ≤
      Bonferroni.lower N ordinary k (Joint.combined N) at hk
  have hH : 0 < H N := P13.hpos (above hn)
  have hc : 0 < R - 18 * 1.710929119554 := by
    norm_num [R]
  exact ⟨k, (mul_pos hc hH).trans_le hk⟩

/-- The direct singleton Bonferroni certificate is positive whenever the
explicit Cut3 error producer is available. This is a separate combinatorial
certificate and does not yet identify its mass with the joint lower sieve. -/
theorem singleton_positive_under_cut3
    (hn : threshold ≤ N) (he : Even N) (hc : R70A17.Cut3 N) :
    0 < ((Base59.single N).card : ℝ) := by
  have hs := (R71A20.single_bonferroni hn he).1
  have herr := R71A16.cut3_error_sharpened hn hc
  have hH : 0 < H N := P13.hpos (above hn)
  have herr' : 34 * totalErr N ≤
      34 * ((2.000000015 / (10 : ℝ)^150) * H N) := by
    calc
      34 * totalErr N ≤ 34 * (2.000000015 * H N / (10 : ℝ)^150) := by
        exact mul_le_mul_of_nonneg_left herr (by norm_num)
      _ = 34 * ((2.000000015 / (10 : ℝ)^150) * H N) := by ring
  have hmul :
      (34 * (2.000000015 / (10 : ℝ)^150) + 792 / (10 : ℝ)^150) * H N <
        0.6075022 * H N := by
    have hc : 34 * (2.000000015 / (10 : ℝ)^150) +
        792 / (10 : ℝ)^150 < (0.6075022 : ℝ) := by norm_num
    exact mul_lt_mul_of_pos_right hc hH
  have hscale : 792 * (H N / (10 : ℝ)^150) =
      (792 / (10 : ℝ)^150) * H N := by ring
  linarith only [hs, herr', hmul, hscale]

/-- A strict combination of the existing Strong66 raw estimate and an
additional bonus estimate would close the exact target. The bonus premise is
isolated here because no current producer proves it. -/
theorem target_from_raw_bonus
    (hn : threshold ≤ N) (he : Even N)
    (hbonus : targetGap * H N ≤
      232.190749692 * (H N / Real.log N) +
      5.3207547 * Third58.refund N -
      447.9181236 * totalErr N) :
    Joint.Pooled N 1.699998 := by
  have hraw := Strong66.raw hn he
  have hH : 0 < H N := P13.hpos (above hn)
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  change (R - 18 * 1.699998) * H N ≤
      sumAP N (small N ordinary) (Joint.combined N)
  unfold targetGap targetCoefficient currentCoefficient R at hbonus
  norm_num [R]
  linarith only [hraw, hbonus, hH]

/-- Exact interface for the missing global margin. Supplying this inequality
alone is sufficient to turn the current lower bound into `Joint.Pooled` at
`1.699998`. -/
theorem target_from_margin
    (hmargin : targetGap * H N ≤
      sumAP N (small N ordinary) (Joint.combined N) -
        currentCoefficient * H N) :
    Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  change (R - 18 * 1.699998) * H N ≤
      sumAP N (small N ordinary) (Joint.combined N)
  unfold targetGap targetCoefficient currentCoefficient R at hmargin
  norm_num [R]
  linarith only [hmargin]

#print axioms trace_R
#print axioms current_bonferroni_positive
#print axioms singleton_positive_under_cut3
#print axioms target_from_raw_bonus
#print axioms target_from_margin
end Article169.R72A02
