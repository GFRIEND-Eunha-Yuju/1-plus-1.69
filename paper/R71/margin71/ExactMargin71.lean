import Strong66

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open scoped Classical

namespace Article169
open Finset Filter Sift Charge55

namespace Joint

/-- The exact exponent gap from the currently proved pooled exponent to 1.699998. -/
theorem exact_margin :
    (1.710929119554 : ℝ) - 1.699998 =
      (10931119554 : ℝ) / 10^12 := by
  norm_num

/-- The exact lower-sieve margin induced by the factor 18 in Joint.Pooled. -/
theorem exact_margin_times_18 :
    18 * ((1.710929119554 : ℝ) - 1.699998) =
      (196760151972 : ℝ) / 10^12 := by
  norm_num

/-- The target coefficient is the current coefficient plus the exact margin. -/
theorem target_coefficient_identity :
    R - 18 * (1.699998 : ℝ) =
      (R - 18 * (1.710929119554 : ℝ)) +
        (196760151972 : ℝ) / 10^12 := by
  linarith [exact_margin_times_18]

/-- This is the decimal ledger budget obtained by adding the exact margin
to the current rounded lower-sieve coefficient. -/
theorem ledger_margin_identity :
    (63.549675117915 : ℝ) + (196760151972 : ℝ) / 10^12 =
      63.746435269887 := by
  norm_num

/-- The rounded target ledger coefficient dominates the exact coefficient
appearing in Joint.Pooled N 1.699998. -/
theorem target_coefficient_le_ledger :
    R - 18 * (1.699998 : ℝ) ≤ (63.746435269887 : ℝ) := by
  norm_num [R]

/-- Exact conditional bridge from the target lower-sieve budget to the
Joint.Pooled target. The remaining work is precisely the hypothesis hm. -/
theorem pooled_target_of_exact_ledger_margin {N : ℕ}
    (hn : threshold ≤ N) (_he : Even N) (_hb : Prefix54.Uniform N)
    (hm : (63.746435269887 : ℝ) * H N ≤
      sumAP N (small N ordinary) (combined N)) :
    Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [hm, P13.hpos (above hn)]

#print axioms exact_margin
#print axioms exact_margin_times_18
#print axioms target_coefficient_identity
#print axioms ledger_margin_identity
#print axioms target_coefficient_le_ledger
#print axioms pooled_target_of_exact_ledger_margin

end Joint
end Article169
