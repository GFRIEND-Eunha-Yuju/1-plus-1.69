import Route52.Checkpoint52

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
open scoped Classical

namespace Article169.R62Q11

open Article169 Filter
open Article169.Joint
open Article169.Sift

/-- The older checked checkpoint has a strictly smaller error parameter. -/
theorem checkpoint_error_lt_r60 :
    (23333 / 10^9 : Real) < (1.85744223 : Real) := by
  norm_num

/-- The exact decimal form of the checkpoint parameter. -/
theorem checkpoint_error_exact :
    (23333 / 10^9 : Real) = (0.000023333 : Real) := by
  norm_num

/-- The coefficient loss contributed by this parameter is exact. -/
theorem checkpoint_error_scaled :
    18 * (23333 / 10^9 : Real) = (0.000419994 : Real) := by
  norm_num

/-- The checkpoint error is nonnegative. -/
theorem checkpoint_error_nonneg :
    (0 : Real) <= 23333 / 10^9 := by
  norm_num

/-- The ordinary-sieve premise in Checkpoint52 is supplied by the checked
J11a lower estimate after unfolding Book52.sift. -/
theorem checkpoint_sift_of_bv {N : Nat}
    (hn : threshold <= N) (he : Even N) (hbv : I19.BVSlice N) :
    9.74131903 * H N < Book52.sift N ordinary := by
  simpa [Book52.sift] using J11a.rough_lower hn he hbv

/-- A genuine stronger pooled estimate from the checked Route52 producer.
The deduction estimate remains an explicit premise. -/
theorem pooled_of_checkpoint52 {N : Nat}
    (hn : threshold <= N) (he : Even N) (hbv : I19.BVSlice N)
    (hded : Checkpoint52.deductions N <= 80.99776326 * H N) :
    Joint.Pooled N (23333 / 10^9) := by
  apply Checkpoint52.sufficient hn (checkpoint_sift_of_bv hn he hbv)
  exact hded

/-- Valid monotonicity direction. A bound at a smaller error parameter implies
the corresponding bound at every larger parameter. -/
theorem pooled_mono {N : Nat} {e0 e1 : Real}
    (hH : 0 <= H N) (he : e0 <= e1)
    (hsmall : Joint.Pooled N e0) :
    Joint.Pooled N e1 := by
  rcases hsmall with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  change (R - 18 * e1) * H N <=
    Bonferroni.lower N ordinary k (Joint.combined N)
  change (R - 18 * e0) * H N <=
    Bonferroni.lower N ordinary k (Joint.combined N) at hk
  have hc : R - 18 * e1 <= R - 18 * e0 := by
    linarith
  exact (mul_le_mul_of_nonneg_right hc hH).trans hk

/-- The stronger checkpoint estimate therefore implies the R60 parameter,
provided the checkpoint premises hold. -/
theorem pooled_checkpoint_implies_r60 {N : Nat}
    (hn : threshold <= N) (he : Even N) (hbv : I19.BVSlice N)
    (hded : Checkpoint52.deductions N <= 80.99776326 * H N) :
    Joint.Pooled N (1.85744223 : Real) := by
  apply pooled_mono (P13.hpos (above hn)).le
    (le_of_lt checkpoint_error_lt_r60)
  exact pooled_of_checkpoint52 hn he hbv hded

/-- This file records only the valid implication shape. -/
theorem pooled_mono_requires_lower {N : Nat} {e0 e1 : Real}
    (hH : 0 <= H N) (he : e0 <= e1)
    (hsmall : Joint.Pooled N e0) :
    Joint.Pooled N e1 :=
  pooled_mono hH he hsmall


/-- The strongest eventual interface available from the checked sources. It
uses the unconditional eventual BV producer, while exposing the deduction
bound as the only remaining numerical premise. -/
theorem pooled_eventually_of_deduction_eventual
    (hded : ∀ᶠ N : Nat in atTop,
      Checkpoint52.deductions N <= 80.99776326 * H N) :
    ∀ᶠ N : Nat in atTop, Even N → Joint.Pooled N (23333 / 10^9) := by
  filter_upwards [J11a.bv_eventually, hded, eventually_ge_atTop threshold]
    with N hbv hd hn he
  exact pooled_of_checkpoint52 hn he hbv hd


/-- The only unconditional pooled producer found in Checkpoint52 is the
much weaker error parameter 188.922148. -/
theorem checkpoint52_unconditional_old :
    ∀ᶠ N : Nat in atTop, Even N → Joint.Pooled N (188.922148 : Real) :=
  Checkpoint52.pooled

/-- The low checkpoint parameter is strictly below the older unconditional
parameter, so the latter cannot be lowered by pooled monotonicity. -/
theorem checkpoint_error_lt_old :
    (23333 / 10^9 : Real) < (188.922148 : Real) := by
  norm_num

end Article169.R62Q11
