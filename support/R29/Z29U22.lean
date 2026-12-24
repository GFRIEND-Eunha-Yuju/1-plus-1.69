import GeoR29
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
namespace Lemma22

/-- Transfer planar integrability and the integral to a measurable hyperbolic domain. -/
theorem area_on {D : Set ℍ} {H : ℍ → ℂ} (hD : MeasurableSet D)
    (hi : Integrable (((fun w : ℍ ↦ (w : ℂ)) '' D).indicator
      (fun v ↦ H (UpperHalfPlane.ofComplex v) / (v.im : ℂ) ^ 2))) :
    IntegrableOn H D ∧
    (∫ w in D, H w) = ∫ z : ℂ, ((fun w : ℍ ↦ (w : ℂ)) '' D).indicator
      (fun v ↦ H (UpperHalfPlane.ofComplex v) / (v.im : ℂ) ^ 2) z := by
  let S := (fun w : ℍ ↦ (w : ℂ)) '' D
  let F := S.indicator (fun v ↦ H (UpperHalfPlane.ofComplex v) / (v.im : ℂ) ^ 2)
  have hz : ∀ z ∉ UpperHalfPlane.upperHalfPlaneSet, F z = 0 := by
    intro z h
    apply Set.indicator_of_notMem
    rintro ⟨w, _, rfl⟩
    exact h w.im_pos
  have pull : (fun w : ℍ ↦ (w.im : ℂ) ^ 2 * F w) = D.indicator H := by
    funext w
    unfold F
    by_cases hw : w ∈ D
    · have hs : (w : ℂ) ∈ S := ⟨w, hw, rfl⟩
      have hn : (w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.im_ne_zero
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hw, UpperHalfPlane.ofComplex_apply,
        UpperHalfPlane.coe_im, mul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    · have hs : (w : ℂ) ∉ S := by
        rintro ⟨u, hu, he⟩
        exact hw (UpperHalfPlane.coe_injective he ▸ hu)
      rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hw, mul_zero]
  have h := R6.C3.area_cancel (F := F) hi hz
  rw [pull, integrable_indicator_iff hD, integral_indicator hD] at h
  exact h

#print axioms area_on

end Lemma22
end R29
end GoldbachBelowTwo.Hydra051.Independent
