import NegHeight61
import EKContII051

/-! Pointwise automorphy of the actual continued series on the critical line.
The action is on the original upper half-plane variable, without a chart change. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw
namespace GoldbachBelowTwo.Hydra051.Invariant61
open Projective59 FoldPairs.RaySum

variable {q : ℕ} [NeZero q] (i : IndexB q) (t : ℝ)

/-- Every element of Γ₀(q) preserves the same cusp row, including at t = 0. -/
theorem invariant {γ : SL2R} (hγ : InGamma0 q γ) (z : ℍ) :
    Regular60.E i (γ • z) (spectral t) = Regular60.E i z (spectral t) := by
  simpa only [Regular60.wave] using Review205.wave_invariant hγ critical (seed i) t z

/-- The invariance field of `FoldPairs.EKBlock.ContRay` for the unshifted row. -/
theorem ray : ∀ z : ℍ,
    Regular60.E i (rayGamma q • z) (spectral t) = Regular60.E i z (spectral t) :=
  invariant i t (rayGamma_mem q)

#print axioms invariant
#print axioms ray
end GoldbachBelowTwo.Hydra051.Invariant61
