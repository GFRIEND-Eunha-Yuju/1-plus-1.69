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
namespace R29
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
namespace Lemma03

/-- Integrate the two partial derivatives using the horizontal identity and vertical FTC. -/
theorem rectangle (a b : ℝ) (ha : a ≤ b) (A B AX BT : ℝ → ℝ → ℂ)
    (_hA : ContinuousOn (Function.uncurry A) (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hB : ContinuousOn (Function.uncurry B) (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hAX : ContinuousOn (Function.uncurry AX) (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hBT : ContinuousOn (Function.uncurry BT) (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (horizontal : (∫ x in a..b, ∫ t in (0 : ℝ)..1, AX x t) =
      ∫ t in (0 : ℝ)..1, A b t - A a t)
    (ht : ∀ x ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (B x) (BT x t) t) :
    (∫ x in a..b, ∫ t in (0 : ℝ)..1, AX x t + BT x t) =
      (∫ t in (0 : ℝ)..1, A b t - A a t) + (∫ x in a..b, B x 1 - B x 0) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hprod : Integrable (Function.uncurry AX)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hAX.integrableOn_compact (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self
        Ioc_subset_Icc_self)
  have houter : IntervalIntegrable (fun x ↦ ∫ t in (0 : ℝ)..1, AX x t) volume a b := by
    simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le ha,
      intervalIntegral.integral_of_le h01]
    exact hprod.integral_prod_left
  have edge (t : ℝ) (ht' : t ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun x ↦ B x t) (Icc a b) :=
    hB.comp (f := fun x ↦ (x, t)) (continuousOn_id.prodMk continuousOn_const)
      (fun _ hx ↦ ⟨hx, ht'⟩)
  have hedges : IntervalIntegrable (fun x ↦ B x 1 - B x 0) volume a b :=
    ((edge 1 ⟨h01, le_rfl⟩).sub (edge 0 ⟨le_rfl, h01⟩)).intervalIntegrable_of_Icc ha
  rw [← horizontal, ← intervalIntegral.integral_add houter hedges]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ha] at hx
  have slice (F : ℝ → ℝ → ℂ)
      (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc (0 : ℝ) 1)) :
      IntervalIntegrable (F x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc h01
    exact hF.comp (f := fun t ↦ (x, t)) (continuousOn_const.prodMk continuousOn_id)
      (fun _ ht' ↦ ⟨hx, ht'⟩)
  have hv : (∫ t in (0 : ℝ)..1, BT x t) = B x 1 - B x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := B x)
      (by rw [uIcc_of_le h01]; exact ht x hx) (slice BT hBT)
  exact (intervalIntegral.integral_add (slice AX hAX) (slice BT hBT)).trans
    (congrArg (fun z ↦ (∫ t in (0 : ℝ)..1, AX x t) + z) hv)

#print axioms rectangle

end Lemma03
end R29
end GoldbachBelowTwo.Hydra051.Independent
