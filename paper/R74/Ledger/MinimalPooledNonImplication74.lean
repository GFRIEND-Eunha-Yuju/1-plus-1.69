import Article169.Joint

/-! A countermodel to an implication between real inequalities.
The variables do not assert realizability by a particular even integer. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace Article169.MinimalPooledNonImplication74
open Sift

def targetCoeff : ℝ := R - 18 * (1.699998 : ℝ)

/-- R70A06.sieve after R71A10.explicit_sharp and Band55.small_error.
The logarithmic term and the refund are retained. -/
def floorCoeff : ℝ := 63.55007878819338957544 - 447.6854255201258 / 10^139

def Ledger (h u refund s : ℝ) : Prop :=
  0 < h ∧ 0 < u ∧ u ≤ h / 10^240 ∧ 0 ≤ refund ∧
  floorCoeff * h + 232.26573920932482 * u + 5.3207547 * refund < s

/-- Both directions hold for the actual sieve, including every truncation k. -/
theorem pooled_iff_sum (N : ℕ) :
    Joint.Pooled N 1.699998 ↔
      targetCoeff * H N ≤ sumAP N (small N ordinary) (Joint.combined N) := by
  constructor
  · rintro ⟨k, hk⟩
    exact hk.trans (Bonferroni.lower_le N ordinary k (Joint.combined N))
  · intro hs
    refine ⟨(small N ordinary).card, ?_⟩
    rw [Joint.full_lower]
    exact hs

/-- The model works even with the logarithmic range forced by K15.huge. -/
theorem witness :
    Ledger 1 (1 / 10^240) 0 63.6 ∧ ¬ targetCoeff * 1 ≤ 63.6 := by
  norm_num [Ledger, floorCoeff, targetCoeff, R]

theorem current_ledger_does_not_imply_target :
    ¬ ∀ h u refund s : ℝ, Ledger h u refund s → targetCoeff * h ≤ s := by
  intro f
  exact witness.2 (f _ _ _ _ witness.1)

/-- The optimal coefficient forced by this scalar interface is floorCoeff. -/
theorem bound_iff (c : ℝ) :
    (∀ h u refund s : ℝ, Ledger h u refund s → c * h ≤ s) ↔ c ≤ floorCoeff := by
  constructor
  · intro f
    by_contra! hc
    let u := min ((c - floorCoeff) / 1000) (1 / 10^240)
    have hu : 0 < u := lt_min (by linarith only [hc]) (by norm_num)
    have hu' : u ≤ (c - floorCoeff) / 1000 := min_le_left _ _
    have hm : Ledger 1 u 0 ((c + floorCoeff) / 2) := by
      refine ⟨by norm_num, hu, min_le_right _ _, le_rfl, ?_⟩
      linarith only [hc, hu']
    linarith only [hc, f _ _ _ _ hm]
  · rintro hc h u r s ⟨hh, hu, _, hr, hs⟩
    linarith only [mul_le_mul_of_nonneg_right hc hh.le, hu, hr, hs]

end Article169.MinimalPooledNonImplication74

#print axioms Article169.MinimalPooledNonImplication74.pooled_iff_sum
#print axioms Article169.MinimalPooledNonImplication74.witness
#print axioms Article169.MinimalPooledNonImplication74.current_ledger_does_not_imply_target
#print axioms Article169.MinimalPooledNonImplication74.bound_iff
