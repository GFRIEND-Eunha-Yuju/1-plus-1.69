import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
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
namespace R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers

namespace R05

/-- The positive square root giving the derivative of the substitution `s = sinh v`. -/
theorem cosh_eq_sqrt_one_add_sinh_sq (v : ℝ) :
    Real.cosh v = Real.sqrt (1 + (Real.sinh v) ^ 2) := by
  rw [← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos v).le]

private theorem jacobian_cancel (v : ℝ) (z : ℂ) :
    |Real.cosh v| • (z / (Real.sqrt (1 + (Real.sinh v) ^ 2) : ℂ)) = z := by
  rw [abs_of_pos (Real.cosh_pos v), ← cosh_eq_sqrt_one_add_sinh_sq, Complex.real_smul,
    mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.cosh_pos v).ne')]

private theorem sinh_image : Real.sinh '' (Set.univ : Set ℝ) = Set.univ :=
  Set.image_univ_of_surjective Real.sinh_surjective

private theorem sinh_deriv :
    ∀ v ∈ (Set.univ : Set ℝ), HasDerivWithinAt Real.sinh (Real.cosh v) Set.univ v :=
  fun v _ ↦ (Real.hasDerivAt_sinh v).hasDerivWithinAt

set_option maxHeartbeats 400000

/-- Change variables by `s = sinh v` on the whole real line with Lebesgue measure. -/
theorem integral_comp_sinh (F : ℝ → ℂ) :
    (∫ v : ℝ, F (Real.sinh v)) = ∫ s : ℝ, F s / (Real.sqrt (1 + s ^ 2) : ℂ) := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (F := ℂ) (f := Real.sinh) (f' := Real.cosh) (s := Set.univ)
    MeasurableSet.univ sinh_deriv Real.sinh_injective.injOn
    (g := fun s : ℝ ↦ F s / (Real.sqrt (1 + s ^ 2) : ℂ))
  rw [sinh_image, setIntegral_univ, setIntegral_univ] at h
  refine Eq.trans ?_ h.symm
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦
    (jacobian_cancel v (F (Real.sinh v))).symm)

/-- Integrability on either side of the whole-line hyperbolic substitution. -/
theorem integrable_comp_sinh_iff (F : ℝ → ℂ) :
    Integrable (fun v : ℝ ↦ F (Real.sinh v)) ↔
      Integrable (fun s : ℝ ↦ F s / (Real.sqrt (1 + s ^ 2) : ℂ)) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (F := ℂ) (f := Real.sinh) (f' := Real.cosh) (s := Set.univ)
    MeasurableSet.univ sinh_deriv Real.sinh_injective.injOn
    (g := fun s : ℝ ↦ F s / (Real.sqrt (1 + s ^ 2) : ℂ))
  rw [sinh_image, integrableOn_univ, integrableOn_univ] at h
  refine Iff.trans ?_ h.symm
  exact integrable_congr (Filter.Eventually.of_forall fun v ↦
    (jacobian_cancel v (F (Real.sinh v))).symm)

#print axioms cosh_eq_sqrt_one_add_sinh_sq
#print axioms integral_comp_sinh
#print axioms integrable_comp_sinh_iff

end R05
end R20
end GoldbachBelowTwo.Hydra051.Independent
