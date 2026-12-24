import UnitGateR27
import GreenFrontR26
import FrontR25
import Front23
import Finish22
import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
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
namespace R28
open R27
open R26
open R25
open R24
open R23
open R22
open R21
open R20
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
namespace Lemma18

/-- All natural powers of the norm are integrable on the unit collar. -/
theorem norm_pow_integrable (f : ℝ → ℂ) (hf : Continuous f) (n : ℕ) :
    Integrable (fun x ↦ ‖f x‖ ^ n) R26.CollarR26.dx := by
  change IntegrableOn (fun x ↦ ‖f x‖ ^ n) (Ioc (0 : ℝ) 1) volume
  exact (hf.norm.pow n).integrableOn_Ioc

/-- The mean of a jointly continuous family is measurable in its parameter. -/
theorem mean_measurable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α] (f : α → ℝ → ℂ)
    (hf : Continuous (Function.uncurry f)) :
    Measurable (fun a ↦ ∫ x, f a x ∂R26.CollarR26.dx) := by
  have : IsFiniteMeasure R26.CollarR26.dx := R26.CollarR26.finite_x
  exact (hf.stronglyMeasurable.integral_prod_right (ν := R26.CollarR26.dx)).measurable

/-- Cauchy–Schwarz against the constant one on the unit collar. -/
theorem mean_bound (f : ℝ → ℂ) (hf : Continuous f) :
    ‖∫ x, f x ∂R26.CollarR26.dx‖ ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂R26.CollarR26.dx) := by
  have : IsProbabilityMeasure R26.CollarR26.dx :=
    ⟨by simp [R26.CollarR26.dx, Real.volume_Ioc]⟩
  have h₂ : MemLp f (ENNReal.ofReal (2 : ℝ)) R26.CollarR26.dx := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
      (norm_pow_integrable f hf 2)
  refine (norm_integral_le_integral_norm f).trans ?_
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two h₂
    (memLp_const (1 : ℂ))
  simpa [Real.rpow_two, Real.sqrt_eq_rpow, integral_const, Measure.real] using h

#print axioms norm_pow_integrable
#print axioms mean_measurable
#print axioms mean_bound

end Lemma18
end R28
end GoldbachBelowTwo.Hydra051.Independent
