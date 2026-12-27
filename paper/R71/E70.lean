import R71A19
import Article169.AllEven
import Strong66

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.E70
open Finset Real Sift
open Article169
variable {N : ℕ}

/-- The full tail price interface with the improved parameter. -/
def LargeTailEstimates5004 : Prop :=
  ∀ N : ℕ, Even N → 4 ≤ N → 10000000 ≤ Real.log N →
    Prices N (fun _ => 1) 1 (0.0420627 * factor)
      (P16.price 0.5004 (Real.log N))

/-- The smaller tail parameter is pointwise cheaper in the Selberg price. -/
theorem price_monotone_5004 {L : ℝ} :
    P16.price 0.5004 L ≤ P16.price 0.501 L := by
  unfold P16.price
  have hd : 0 < (0.372 : ℝ) * 0.65 * 0.245^2 := by norm_num
  have hr : 0 ≤ (1 - bAll) / bAll := by norm_num [bAll]
  have hnum :
      0.5004 * (1 - bAll) / bAll +
          1.000001 * 2.51012 * Real.exp (-L / 100) / L ≤
      0.501 * (1 - bAll) / bAll +
          1.000001 * 2.51012 * Real.exp (-L / 100) / L := by
    have h : (0.5004 : ℝ) * (1 - bAll) / bAll ≤
        0.501 * (1 - bAll) / bAll := by
      apply div_le_div_of_nonneg_right
      · exact mul_le_mul_of_nonneg_right (by norm_num) (by norm_num [bAll])
      · norm_num [bAll]
    linarith
  exact add_le_add (div_le_div_of_nonneg_right hnum hd.le) le_rfl

/-- The area/Selberg part of the tail certificate is independently exposed. -/
theorem area_mass_bridge (he : Even N) (hn : 4 ≤ N)
    (hl : 10000000 ≤ Real.log N) :
    R70A19.area N (R70A19.boundary N) /
        R70A19.mass N (R70A19.level N) ≤ 0.013775 * H N := by
  have ht : 980 ≤ Real.log N := by linarith
  have hg : 0 < R70A19.mass N (R70A19.level N) :=
    Selberg.G_pos he (R70A19.level_bounds ht).1 _
  refine (div_le_div_of_nonneg_right (R70A19.area_large hl) hg.le).trans ?_
  rw [H]
  field_simp
  linarith only [
    mul_le_mul_of_nonneg_right (R70A19.mass_large he hn hl)
      (Nat.cast_nonneg (α := ℝ) N),
    mul_nonneg (sq_nonneg (Real.log N)) (Nat.cast_nonneg (α := ℝ) N),
    R70A19.mass_large he hn hl, sq_nonneg (Real.log N)]

theorem boundary_mass_error (hn : 4 ≤ N)
    (hl : 10000000 ≤ Real.log N) :
    (R70A19.boundary N : ℝ) ≤ 0.000015 * H N :=
  R70A19.boundary_small hn hl

/-- The R71 tail certificate supplies the upper half of the new price interface. -/
theorem upper_half (he : Even N) (hn : 4 ≤ N) (hl : 10000000 ≤ Real.log N) :
    wedgeSum bAll N (fun _ => 1) ≤
      P16.price 0.5004 (Real.log N) * (1 * H N) :=
  R71A19.tail_upper_5004 he hn hl

/-- The old tail interface is still available after the new estimate. -/
theorem upper_half_old (he : Even N) (hn : 4 ≤ N) (hl : 10000000 ≤ Real.log N) :
    wedgeSum bAll N (fun _ => 1) ≤
      P16.price 0.501 (Real.log N) * (1 * H N) := by
  refine (upper_half he hn hl).trans ?_
  exact mul_le_mul_of_nonneg_right (price_monotone_5004)
    (by simpa using (P13.hpos (by omega)).le)

/-- With the missing free-sum lower bound supplied, the improved tail does
    propagate through the AllEven weighted-transfer step. -/
theorem large_tail_transfer
    (h : LargeTailEstimates5004) (he : Even N) (hn : 4 ≤ N)
    (hl : 10000000 ≤ Real.log N) :
    0.02824985926 * H N < (D bAll N : ℝ) := by
  refine weighted_transfer hn (by norm_num)
    (fun _ _ => ⟨zero_le_one, le_rfl⟩) (h N he hn hl) ?_
  have hp : P16.price 0.5004 (Real.log N) <
      0.0420627 - 0.02824985926 :=
    (price_monotone_5004.trans_lt
      (P16.large (by linarith only [hl])) )
  linarith only [hp, factor_gt]

/-- The exact gain from changing the tail parameter from 0.501 to 0.5004. -/
def tailParameterGain : ℝ :=
  (0.501 - 0.5004) * ((1 - bAll) / bAll) /
    (0.372 * 0.65 * 0.245^2)

theorem price_gap {L : ℝ} :
    P16.price 0.501 L - P16.price 0.5004 L = tailParameterGain := by
  unfold P16.price tailParameterGain
  ring

theorem tail_parameter_gain_bound :
    0 ≤ tailParameterGain ∧
      tailParameterGain < 0.1967601519657 := by
  constructor
  · unfold tailParameterGain
    norm_num [bAll]
  · unfold tailParameterGain
    norm_num [bAll]

theorem tail_parameter_gain_tight :
    tailParameterGain < 17 / 10^6 := by
  unfold tailParameterGain
  norm_num [bAll]

/-- The exact margin needed to move the current pooled lower bound to
    1.699998. -/
theorem pooled_target_of_margin (hn : threshold ≤ N)
    (h : 63.7464352698807 * H N ≤
      sumAP N (small N ordinary) (Joint.combined N)) :
    Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  have hH : 0 < H N := P13.hpos (above hn)
  nlinarith [h, hH]

/-- A ledger credit must still be supplied by the global assembly. The
tail-price improvement alone is smaller than this required credit. -/
theorem pooled_target_of_ledger_credit (hn : threshold ≤ N) (credit : ℝ)
    (hledger :
      63.549675117915 * H N + credit ≤
        sumAP N (small N ordinary) (Joint.combined N))
    (hcredit : 0.1967601519657 * H N ≤ credit) :
    Joint.Pooled N 1.699998 := by
  apply pooled_target_of_margin hn
  have hH : 0 < H N := P13.hpos (above hn)
  nlinarith [hledger, hcredit, hH]

end Article169.E70
#print axioms Article169.E70.price_monotone_5004
#print axioms Article169.E70.area_mass_bridge
#print axioms Article169.E70.boundary_mass_error
#print axioms Article169.E70.upper_half
#print axioms Article169.E70.large_tail_transfer
#print axioms Article169.E70.price_gap
#print axioms Article169.E70.tail_parameter_gain_bound
#print axioms Article169.E70.tail_parameter_gain_tight
#print axioms Article169.E70.pooled_target_of_margin
#print axioms Article169.E70.pooled_target_of_ledger_credit
