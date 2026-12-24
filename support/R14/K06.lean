import Printed13
import I14
import H13
import H18
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace K06

variable {X Y : ℝ} {g : ℝ → ℂ}

private theorem test_zero (hg : BesselPort214.Ord.T17Paper.Test X Y g)
    {x : ℝ} (hp : 0 < x) (hout : x ∉ Icc X (8 * X)) : g x = 0 := by
  by_contra hn
  apply hout
  apply hg.support
  exact subset_closure (show x ∈ Function.support g ∩ Ioi 0 from ⟨hn, hp⟩)

/-- Each continuous multiplier gives an integrable weighted test on the positive half-line. -/
theorem integrable_mul_weight (hx : 0 < X)
    (hg : BesselPort214.Ord.T17Paper.Test X Y g)
    {f : ℝ → ℂ} (hf : Continuous f) :
    Integrable (fun x : ℝ => f x * (g x / (x : ℂ))) (volume.restrict (Ioi 0)) := by
  have hs : Icc X (8 * X) ⊆ Ioi (0 : ℝ) := fun _ hx' => hx.trans_le hx'.1
  have hw : ContinuousOn (fun x : ℝ => g x / (x : ℂ)) (Icc X (8 * X)) :=
    (hg.smooth.continuousOn.mono hs).div₀ Complex.continuous_ofReal.continuousOn
      (fun _ hx' => Complex.ofReal_ne_zero.mpr (hx.trans_le hx'.1).ne')
  refine (hf.continuousOn.mul hw).integrableOn_Icc.of_forall_sdiff_eq_zero
    measurableSet_Ioi ?_
  intro x hx'
  simp [test_zero hg hx'.1 hx'.2]

/-- Integrability in the test variable holds for every parameter, without an almost-everywhere restriction. -/
theorem integrable_x (hx : 0 < X) (hg : BesselPort214.Ord.T17Paper.Test X Y g)
    {F : ℝ → ℝ → ℂ} (hc : Continuous (Function.uncurry F)) (u : ℝ) :
    Integrable (fun x : ℝ => F x u * (g x / (x : ℂ))) (volume.restrict (Ioi 0)) :=
  integrable_mul_weight hx hg (f := fun x => F x u)
    (hc.comp (continuous_id.prodMk (continuous_const (y := u))))

/-- Dominate by the product of the test weight norm and the given integrable envelope.
The interface retains positivity of a. Integrability of the envelope already suffices. -/
theorem integrable_prod (hx : 0 < X) (hg : BesselPort214.Ord.T17Paper.Test X Y g)
    {a : ℝ} (_ha : 0 < a) {F : ℝ → ℝ → ℂ} (hc : Continuous (Function.uncurry F))
    (hF : ∀ x u : ℝ, X ≤ x → ‖F x u‖ ≤ Real.exp (-a * Real.cosh u))
    (hi : Integrable (fun u : ℝ => Real.exp (-a * Real.cosh u))) :
    Integrable (Function.uncurry (fun x u : ℝ => F x u * (g x / (x : ℂ))))
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hw : Integrable (fun x : ℝ => g x / (x : ℂ)) (volume.restrict (Ioi 0)) := by
    simpa only [one_mul] using
      (integrable_mul_weight hx hg (f := fun _ => 1) continuous_const)
  refine (hw.norm.mul_prod hi).mono' ?_ ?_
  · exact hc.aestronglyMeasurable.mul hw.aestronglyMeasurable.comp_fst
  · have hp : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod volume, z.1 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hp] with z hz
    change ‖F z.1 z.2 * (g z.1 / (z.1 : ℂ))‖ ≤
      ‖g z.1 / (z.1 : ℂ)‖ * Real.exp (-a * Real.cosh z.2)
    by_cases h : X ≤ z.1
    · rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hF _ _ h) (norm_nonneg _)
    · simp [test_zero hg hz (fun hmem => h hmem.1)]

section Fubini

variable (hx : 0 < X) (hg : BesselPort214.Ord.T17Paper.Test X Y g)
    {a : ℝ} (ha : 0 < a) {F : ℝ → ℝ → ℂ} (hc : Continuous (Function.uncurry F))
    (hF : ∀ x u : ℝ, X ≤ x → ‖F x u‖ ≤ Real.exp (-a * Real.cosh u))
    (hi : Integrable (fun u : ℝ => Real.exp (-a * Real.cosh u)))

include hx hg ha hc hF hi

theorem integrable_integral_x :
    Integrable (fun u : ℝ => ∫ x in Ioi (0 : ℝ), F x u * (g x / (x : ℂ))) :=
  (integrable_prod hx hg ha hc hF hi).integral_prod_right

theorem integral_swap :
    (∫ x in Ioi (0 : ℝ), ∫ u : ℝ, F x u * (g x / (x : ℂ))) =
      ∫ u : ℝ, ∫ x in Ioi (0 : ℝ), F x u * (g x / (x : ℂ)) :=
  integral_integral_swap (integrable_prod hx hg ha hc hF hi)

/-- Fubini in the form with the test weight outside the inner kernel integral. -/
theorem integral_swap_mul :
    (∫ x in Ioi (0 : ℝ), (∫ u : ℝ, F x u) * (g x / (x : ℂ))) =
      ∫ u : ℝ, ∫ x in Ioi (0 : ℝ), F x u * (g x / (x : ℂ)) := by
  simpa only [integral_mul_const] using integral_swap hx hg ha hc hF hi

end Fubini

#print axioms integrable_mul_weight
#print axioms integrable_x
#print axioms integrable_prod
#print axioms integrable_integral_x
#print axioms integral_swap
#print axioms integral_swap_mul
end K06
end R14
end GoldbachBelowTwo.Hydra051.Independent
