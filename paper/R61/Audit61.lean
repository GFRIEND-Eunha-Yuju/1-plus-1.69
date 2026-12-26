import R61.Q01
import R61.Q02
import R61.Q03
import R61.Q04
import R61.Q05
import R61.Q06
import R61.Q07
import R61.Q08
import R61.Q09
import R61.Q10
import R61.Q11
import R61.Q12
import R61.Q13
import R61.Q14
import R61.Q15
import R61.Q16
import R61.Q19
import R61.Q20
import R61.Q21
import R61.Q22

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open scoped Classical

namespace Article169.Audit61

open Article169
open Article169.Sift

/-- The R61 checked chain, with its two unresolved analytic inputs explicit. -/
theorem conditional_chain
    (hUniform : ∀ N, Even N → threshold ≤ N → Prefix54.Uniform N)
    (hSufficient : ∀ N, Even N → threshold ≤ N → Pool60.sufficient N) :
    (∀ N, Even N → threshold ≤ N →
      0 < Sift.sumAP N (Sift.small N ordinary) (Joint.combined N) ∧
      Joint.Pooled N 1.85744223) ∧
    Statement312 := by
  constructor
  · intro N he hn
    exact BQ21.joint_mass_pos_and_pooled hn he (hUniform N he hn)
  · exact BQ15.conditional_end hUniform hSufficient

end Article169.Audit61

#print axioms Article169.Audit61.conditional_chain
