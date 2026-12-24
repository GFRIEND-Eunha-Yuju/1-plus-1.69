import PublishedR36
import LimitR36
import GroundR35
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
namespace R37
open R36
open R35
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
namespace Lemma01
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem smooth_sum {q : ℕ} [NeZero q] {α : Type} (s : Finset α) (φ : α → ℍ → ℂ)
    (a : α → ℂ) (h : ∀ i, R25.CuspR25.Smooth q (φ i)) :
    R25.CuspR25.Smooth q (fun z => ∑ i ∈ s, a i * φ i z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ContDiffOn.sum (s := s) (f := fun i z => a i * φ i (UpperHalfPlane.ofComplex z))
      fun i _ => contDiffOn_const.mul (h i).smooth
  · intro γ hγ z
    exact Finset.sum_congr rfl fun i _ => congrArg (a i * ·) ((h i).inv γ hγ z)
  · choose B hB using fun i => (h i).bdd
    refine ⟨∑ i ∈ s, ‖a i‖ * B i, fun z => ?_⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB i z) (norm_nonneg _)
  · exact memLp_finsetSum s (f := fun i z => a i * φ i z)
      fun i _ => (h i).mem.const_mul (a i)
  · intro σ hσ y hy
    have hc (i : α) : Continuous (φ i) := by
      simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using
        (h i).smooth.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
          (fun z => z.im_pos)
    have hp : Continuous (fun x : ℝ => hpt x y hy) := by
      apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      change Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I)
      fun_prop
    have hi (i : α) : IntervalIntegrable
        (fun x : ℝ => a i * φ i (σ • hpt x y hy)) volume 0 1 :=
      (continuous_const.mul ((hc i).comp (hp.const_smul σ))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum (f := fun i x => a i * φ i (σ • hpt x y hy))
      (fun i _ => hi i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, (h i).mean σ hσ y hy, mul_zero]

#print axioms smooth_sum
end Lemma01
end R37
end GoldbachBelowTwo.Hydra051.Independent
