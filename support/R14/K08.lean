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

namespace K08

/-- Apply the same positive half-line estimate to both reflections of the norm.
The sign assumptions on the parameters are only needed to establish the input estimate. -/
theorem norm_integral_le_two_mul_of_Ioi (g : ℝ → ℂ) (hg : Integrable g) {Y B C : ℝ}
    (hy : 0 < Y) (hB : 0 ≤ B) (h0 : ∀ u, ‖g u‖ ≤ B)
    (h1 : ∀ u, 0 < |u| → ‖g u‖ ≤ B / (Y * Real.sinh |u|))
    (aux : ∀ p : ℝ → ℝ, IntegrableOn p (Ioi 0) →
      (∀ u, 0 < u → p u ≤ B) → (∀ u, 0 < u → p u ≤ B / (Y * Real.sinh u)) →
      (∫ u in Ioi (0 : ℝ), p u) ≤ C) :
    ‖∫ u : ℝ, g u‖ ≤ 2 * C := by
  clear hy hB
  have hpos : (∫ u in Ioi (0 : ℝ), ‖g u‖) ≤ C := by
    refine aux (fun u ↦ ‖g u‖) hg.norm.integrableOn (fun u _ ↦ h0 u) ?_
    intro u hu
    simpa only [abs_of_pos hu] using h1 u (abs_pos.mpr hu.ne')
  have hneg : (∫ u in Ioi (0 : ℝ), ‖g (-u)‖) ≤ C := by
    refine aux (fun u ↦ ‖g (-u)‖) hg.norm.comp_neg.integrableOn (fun u _ ↦ h0 (-u)) ?_
    intro u hu
    simpa only [abs_neg, abs_of_pos hu] using h1 (-u) (abs_pos.mpr (neg_ne_zero.mpr hu.ne'))
  rw [integral_comp_neg_Ioi 0 (fun u ↦ ‖g u‖), neg_zero] at hneg
  refine (norm_integral_le_integral_norm g).trans ?_
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hg.norm.integrableOn
    hg.norm.integrableOn, two_mul]
  exact add_le_add hneg hpos

#print axioms norm_integral_le_two_mul_of_Ioi

end K08
end R14
end GoldbachBelowTwo.Hydra051.Independent
