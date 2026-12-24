import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
import FinalR28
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
namespace R35
open R34
open R33
open R32 R31
open R30
open R29
open R28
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
namespace Lemma11
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

open FieldR28 (FieldFn)

/-- Exponential growth of the squared norm after subtracting the horizontal mean. -/
theorem bound {F : FieldFn} (h : FieldR28.Smooth F) {A m : ℝ}
    (bd : ∀ u, 0 ≤ u → ∀ x ∈ Icc (0 : ℝ) 1, ‖F u x‖ ≤ A * Real.exp (m * u)) :
    let H : FieldFn := fun u x ↦ F u x - ∫ y, F u y ∂dx
    ∃ C d : ℝ, ∀ u, 0 ≤ u → FieldR28.sq H u ≤ C * Real.exp (d * u) := by
  intro H
  refine ⟨(2 * A) ^ 2, 2 * m, ?_⟩
  intro u hu
  have mass : dx.real univ = 1 := by
    simp [R26.CollarR26.dx, Measure.real, Real.volume_Ioc]
  have hF : ∀ᵐ x ∂R26.CollarR26.dx, ‖F u x‖ ≤ A * Real.exp (m * u) := by
    unfold R26.CollarR26.dx
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact bd u hu x (Ioc_subset_Icc_self hx)
  have hmean : ‖∫ y, F u y ∂dx‖ ≤ A * Real.exp (m * u) := by
    simpa only [mass, mul_one] using norm_integral_le_of_norm_le_const hF
  have hc : Continuous (H u) :=
    (FieldR28.slice (ContDiff.continuous h) u).sub continuous_const
  have hi : Integrable (fun x ↦ ‖H u x‖ ^ 2) dx := (hc.norm.pow 2).integrableOn_Ioc
  calc
    FieldR28.sq H u ≤ ∫ _ : ℝ, (2 * (A * Real.exp (m * u))) ^ 2 ∂dx := by
      refine integral_mono_ae hi (integrable_const _) ?_
      filter_upwards [hF] with x hx
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add hx hmean)
    _ = (2 * A) ^ 2 * Real.exp (2 * m * u) := by
      rw [integral_const, mass, one_smul, show 2 * m * u = m * u + m * u by ring,
        Real.exp_add]
      ring

#print axioms bound

end Lemma11
end R35
end GoldbachBelowTwo.Hydra051.Independent
