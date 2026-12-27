import Article169.Joint

/-!
# Corrected parameterized Pooled-to-D bridge

This file separates two parameters that are easy to conflate.

* er is the error parameter of Joint.Pooled.
* b170 = 349999 / 500000 is the exponent in D b170 N.

The special theorem below deliberately uses er = 1.699998. That value is
the pooled error parameter in that theorem. It is not the Li--Liu exponent.
The exponent remains b170 in the conclusion D b170 N.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open scoped Classical

namespace Article169.R73PooledToDBridgeCorrected
open Article169

/-- General parameterized bridge from the three joint ledgers to the
explicit D_{0.699998} lower bound. -/
theorem pooled_to_D_b170
    {N : ℕ} (hn : threshold ≤ N)
    {er ea eb : ℝ}
    (hP : Joint.Pooled N er)
    (hG : Joint.Groups N ea)
    (hU : Pricing.Upper N eb)
    (hE : 1 / 10^98 ≤ ea)
    (hFee : er + ea + eb + 1 / 10^98 ≤ 1 / 25000) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  exact Joint.from_groups hn hP hG hU hE hFee

/-- Target-error specialization with er = 1.699998.

Here 1.699998 is the supplied pooled error parameter. The exponent in
the D-count remains b170 = 349999/500000. -/
theorem target_er_1p699998_to_D_b170
    {N : ℕ} (hn : threshold ≤ N)
    {ea eb : ℝ}
    (hP : Joint.Pooled N (1.699998 : ℝ))
    (hG : Joint.Groups N ea)
    (hU : Pricing.Upper N eb)
    (hE : 1 / 10^98 ≤ ea)
    (hFee :
      (1.699998 : ℝ) + ea + eb + 1 / 10^98 ≤ 1 / 25000) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  exact pooled_to_D_b170 hn hP hG hU hE hFee

/-- The two constants have distinct formal roles. -/
theorem parameter_roles :
    (1.699998 : ℝ) = 1 + b170 ∧
    b170 = 349999 / 500000 := by
  constructor
  · norm_num [b170]
  · norm_num [b170]

#print axioms pooled_to_D_b170
#print axioms target_er_1p699998_to_D_b170
#print axioms parameter_roles
end Article169.R73PooledToDBridgeCorrected
