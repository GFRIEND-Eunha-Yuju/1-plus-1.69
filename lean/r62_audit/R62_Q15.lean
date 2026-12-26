import Q15

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
open scoped Classical

namespace Article169.R62Q15

open Article169

/-! R62-Q15 is an import/type audit. The only mathematical declarations in
this file are wrappers around declarations already present in the checked R60
source. Nero-Lean and DistriLake are not imported because the inspected
copies contain no Goldbach theorem module. -/

#check Article169.BQ15.conditional_end
#check Article169.Pool60.pooled
#check Article169.Pool60.sufficient
#check Article169.Pool60.combine
#check Article169.Prefix54.Uniform
#check Article169.Joint.Pooled

/-- The exact R60 Joint.Pooled producer that is actually available after the
checked import chain. It still consumes the explicit uniformity premise. -/
theorem r60_joint_pooled_producer {N : Nat}
    (hn : threshold <= N) (he : Even N) (hu : Prefix54.Uniform N) :
    Joint.Pooled N 1.85744223 := by
  exact Pool60.pooled hn he hu

/-- The exact endpoint type exposed by the R61 Q15 wrapper. This records both
remaining inputs instead of silently treating either one as proved. -/
theorem endpoint_type
    (hUniform : forall N, Even N -> threshold <= N -> Prefix54.Uniform N)
    (hSufficient : forall N, Even N -> threshold <= N -> Pool60.sufficient N) :
    Statement312 := by
  intro N hEven hThreshold
  exact Pool60.combine hThreshold hEven
    (hUniform N hEven hThreshold) (hSufficient N hEven hThreshold)

end Article169.R62Q15
