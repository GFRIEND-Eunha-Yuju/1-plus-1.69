import R61.Base61

/-! The R61 endpoint, with the two genuinely independent pointwise inputs
made explicit. Base61 mixed-count quantities remain available for later
bridges, but no such bridge is assumed silently here. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.BQ15

open Article169

/-- The strongest endpoint currently supported by the checked R60 route.
The distribution input and the numerical sufficiency input are separate
because Pool60.combine consumes them separately. -/
theorem conditional_end
    (hUniform : ∀ N, Even N → threshold ≤ N → Prefix54.Uniform N)
    (hSufficient : ∀ N, Even N → threshold ≤ N → Pool60.sufficient N) :
    Statement312 := by
  intro N hEven hThreshold
  exact Pool60.combine hThreshold hEven
    (hUniform N hEven hThreshold) (hSufficient N hEven hThreshold)

end Article169.BQ15
