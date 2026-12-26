import Route60.Pool60

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open scoped Classical

namespace Article169.R62Q18

open Article169
open Article169.Sift
open Article169.Bonferroni
open Article169.Pool60
open Article169.Window60
open Article169.BQ19

/-!
R62-Q18 is an exact rational audit of the three alternatives in Pool60.sufficient.
All decimal constants below are represented by their terminating rational values.
The theorems in this file separate coefficient arithmetic from analytic producers.
No theorem here promotes a consumer hypothesis to an unconditional estimate.
-/

def refundCoeff : ℚ := 53207547 / 10^7
def branch1Target : ℚ := 6091237722627 / 10^11
def branch1Anchor : ℚ := 6091243913292 / 10^11
def branch2Target : ℚ := 73315721247 / 10^11
def branch2Slope : ℚ := 5595322 / 10^7
def branch2WindowCap : ℚ := 111971445122 / 10^11
def branch2GrossCap : ℚ := 730595305792 / 10^12
def branch2ChargeLower : ℚ := 73315919865 / 10^11
def branch3Target : ℚ := 58584621191 / 10^11
def branch3PositiveLower : ℚ := 58291576863 / 10^11
def branch3CandidatesLower : ℚ := 58584965117 / 10^11
def branch3Q19Target : ℚ := 582912329372 / 10^12
def countTarget : ℚ := 3439258 / 10^12
def pooledParameter : ℚ := 185744223 / 10^8
def pooledMargin : ℚ := 42638707390916429880849833 / 700000000000000000000000

theorem exact_pooled_margin :
    (R - 18 * (pooledParameter : ℝ)) = (pooledMargin : ℝ) := by
  norm_num [R, pooledParameter, pooledMargin]

theorem pooled_margin_positive : 0 < R - 18 * (pooledParameter : ℝ) := by
  norm_num [R, pooledParameter]

theorem branch1_anchor_above_pooled_margin :
    (pooledMargin : ℚ) < branch1Anchor := by
  norm_num [pooledMargin, branch1Anchor]

theorem exact_refundCoeff : refundCoeff = 53207547 / 10000000 := by
  norm_num [refundCoeff]

theorem exact_branch1_gap :
    branch1Anchor - branch1Target = 6190665 / 10^11 := by
  norm_num [branch1Anchor, branch1Target]

theorem exact_branch1_order : branch1Target < branch1Anchor := by
  norm_num [branch1Anchor, branch1Target]

theorem exact_branch2_window_gap :
    branch2WindowCap - branch2Target = 38655723875 / 10^11 := by
  norm_num [branch2WindowCap, branch2Target]

theorem exact_branch2_gross_gap :
    branch2Target - branch2GrossCap = 2561906678 / 10^12 := by
  norm_num [branch2Target, branch2GrossCap]

theorem exact_branch2_charge_gap :
    branch2ChargeLower - branch2Target = 198618 / 10^11 := by
  norm_num [branch2ChargeLower, branch2Target]

theorem exact_branch3_candidate_gap :
    branch3CandidatesLower - branch3Target = 343926 / 10^11 := by
  norm_num [branch3CandidatesLower, branch3Target]

theorem exact_branch3_positive_gap :
    branch3Target - branch3PositiveLower = 293044328 / 10^11 := by
  norm_num [branch3Target, branch3PositiveLower]

theorem exact_branch3_q19_gap :
    branch3Target - branch3Q19Target = 2933882538 / 10^12 := by
  norm_num [branch3Target, branch3Q19Target]

theorem exact_branch2_gross_stronger : branch2GrossCap < branch2Target := by
  norm_num [branch2GrossCap, branch2Target]

theorem exact_branch3_candidate_stronger : branch3Target < branch3CandidatesLower := by
  norm_num [branch3Target, branch3CandidatesLower]

theorem real_constant_normalization :
    (60.91237722627 : ℝ) = branch1Target ∧
    (60.91243913292 : ℝ) = branch1Anchor ∧
    (5.3207547 : ℝ) = refundCoeff ∧
    (0.73315721247 : ℝ) = branch2Target ∧
    (0.5595322 : ℝ) = branch2Slope ∧
    (1.11971445122 : ℝ) = branch2WindowCap ∧
    (0.730595305792 : ℝ) = branch2GrossCap ∧
    (0.73315919865 : ℝ) = branch2ChargeLower ∧
    (0.58584621191 : ℝ) = branch3Target ∧
    (0.58291576863 : ℝ) = branch3PositiveLower ∧
    (0.58584965117 : ℝ) = branch3CandidatesLower ∧
    (0.582912329372 : ℝ) = branch3Q19Target ∧
    ((3439258 : ℝ) / 10^12) = countTarget ∧
    (1.85744223 : ℝ) = pooledParameter := by
  norm_num [branch1Target, branch1Anchor, refundCoeff, branch2Target,
    branch2Slope, branch2WindowCap, branch2GrossCap, branch2ChargeLower,
    branch3Target, branch3PositiveLower, branch3CandidatesLower,
    branch3Q19Target, countTarget, pooledParameter]

theorem pool60_full_exact {N : ℕ} (hn : threshold ≤ N) (he : Even N)
    (hb : Prefix54.Uniform N) :
    (branch1Anchor : ℝ) * H N + (refundCoeff : ℝ) * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  have h := Pool60.full hn he hb
  norm_num [branch1Anchor, refundCoeff] at h ⊢
  exact h

theorem window60_upper_exact {N : ℕ} (hn : threshold ≤ N) (he : Even N)
    (hb : Prefix54.Uniform N) :
    Shift59.shiftedNet N 0.2945 +
        (branch2Slope : ℝ) * ((Band59.short N).card : ℝ) <
      (branch2WindowCap : ℝ) * H N := by
  have h := Window60.upper hn he hb
  norm_num [branch2Slope, branch2WindowCap] at h ⊢
  exact h

theorem q19_positive_count_exact {N : ℕ} (hn : threshold ≤ N) (he : Even N)
    (hb : Prefix54.Uniform N) :
    (branch3PositiveLower : ℝ) * H N <
      ((BQ19.positive N).card : ℝ) := by
  have h := BQ19.positive_count hn he hb
  norm_num [branch3PositiveLower] at h ⊢
  exact h

theorem pool60_candidates_exact {N : ℕ} (hn : threshold ≤ N) (he : Even N)
    (hb : Prefix54.Uniform N) :
    (branch3CandidatesLower : ℝ) * H N <
      ((BQ19.positive N).card : ℝ) := by
  have h := Pool60.candidates hn he hb
  norm_num [branch3CandidatesLower] at h ⊢
  exact h

theorem gross_cap_suffices {H X : ℚ} (hH : 0 ≤ H)
    (hX : X ≤ branch2GrossCap * H) :
    X ≤ branch2Target * H := by
  have hc : branch2GrossCap ≤ branch2Target := by
    norm_num [branch2GrossCap, branch2Target]
  exact hX.trans (mul_le_mul_of_nonneg_right hc hH)

theorem window_cap_does_not_close :
    ∃ H X Y : ℚ, 0 < H ∧ 0 ≤ Y ∧
      X + branch2Slope * Y < branch2WindowCap * H ∧
      ¬ X ≤ branch2Target * H := by
  refine ⟨1, (branch2Target + branch2WindowCap) / 2, 0, by norm_num,
    by norm_num, ?_, ?_⟩
  · norm_num [branch2Target, branch2WindowCap, branch2Slope]
  · norm_num [branch2Target, branch2WindowCap]

theorem branch1_anchor_does_not_close :
    ∃ H X : ℚ, 0 < H ∧ X ≤ branch1Anchor * H ∧
      ¬ X ≤ branch1Target * H := by
  refine ⟨1, (branch1Target + branch1Anchor) / 2, by norm_num, ?_, ?_⟩
  · norm_num [branch1Target, branch1Anchor]
  · norm_num [branch1Target, branch1Anchor]

theorem branch3_lower_does_not_close :
    ∃ H A : ℚ, 0 < H ∧ branch3PositiveLower * H < A ∧
      ¬ A ≤ branch3Target * H := by
  refine ⟨1, branch3Target + 1, by norm_num, ?_, ?_⟩
  · norm_num [branch3PositiveLower, branch3Target]
  · norm_num [branch3Target]

theorem numerical_audit :
    0 < branch1Anchor - branch1Target ∧
    branch2Target < branch2WindowCap ∧
    branch2GrossCap < branch2Target ∧
    branch3Target < branch3CandidatesLower ∧
    branch3PositiveLower < branch3Target ∧
    branch3Q19Target < branch3Target := by
  norm_num [branch1Anchor, branch1Target, branch2Target, branch2WindowCap,
    branch2GrossCap, branch3Target, branch3CandidatesLower,
    branch3PositiveLower, branch3Q19Target]

#print axioms numerical_audit
#print axioms pool60_full_exact
#print axioms window60_upper_exact
#print axioms q19_positive_count_exact
#print axioms pool60_candidates_exact

end Article169.R62Q18

