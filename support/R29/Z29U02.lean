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
namespace Lemma02

/-- The integral of the horizontal derivative is the right edge minus the left edge. -/
theorem horizontal (a b : ℝ) (ha : a ≤ b) (A AX : ℝ → ℝ → ℂ)
    (hAX : ContinuousOn (Function.uncurry AX) (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hA : ContinuousOn (Function.uncurry A) (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hder : ∀ x ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ A r t) (AX x t) x) :
    (∫ x in a..b, ∫ t in (0 : ℝ)..1, AX x t) = ∫ t in (0 : ℝ)..1, A b t - A a t := by
  have hint : IntegrableOn (Function.uncurry AX) (uIoc a b ×ˢ uIoc (0 : ℝ) 1) := by
    rw [uIoc_of_le ha, uIoc_of_le zero_le_one]
    exact (hAX.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hint]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hc : ContinuousOn (fun x : ℝ ↦ (x, t)) (Icc a b) := by fun_prop
  have hm : MapsTo (fun x ↦ (x, t)) (Icc a b) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    fun _ hx ↦ ⟨hx, ht⟩
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun x ↦ A x t) (f' := fun x ↦ AX x t) ha (hA.comp hc hm)
    (fun x hx ↦ hder x (mem_Icc_of_Ioo hx) t ht)
    ((hAX.comp hc hm).intervalIntegrable_of_Icc ha)

#print axioms horizontal

end Lemma02
end R29
end GoldbachBelowTwo.Hydra051.Independent
