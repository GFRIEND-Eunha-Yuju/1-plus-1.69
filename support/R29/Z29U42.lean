import FloorR29
import Z29U23
import SeparationR29
import Z29U24
import Z29U22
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
namespace Lemma42

open R18.ClassicalTrace

variable {q : ℕ} [NeZero q] (J : Incident q) {f : ℍ → ℂ}

/-- The horizontal restriction has period one at every log-height. -/
lemma hor_periodic (hf : Space23.invariant q f) (l : J.ι) (u : ℝ) :
    Function.Periodic (fun x : ℝ ↦ f (EdgeR27.point J l x u)) 1 := by
  intro x
  have hn : (Real.exp (-u / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  exact mul_left_cancel₀ hn (R28.Lemma23.scaled_periodic J hf l u x)

#print axioms hor_periodic

/-- Joint continuity in log-height and horizontal coordinate. -/
lemma hor_continuous_joint (hf : Continuous f) (l : J.ι) :
    Continuous (fun p : ℝ × ℝ ↦ f (EdgeR27.point J l p.2 p.1)) := by
  have hz : Continuous (fun p : ℝ × ℝ ↦ hpt p.2 (Real.exp p.1) (Real.exp_pos _)) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun p : ℝ × ℝ ↦ (p.2 : ℂ) + (Real.exp p.1 : ℂ) * Complex.I)
    fun_prop
  exact hf.comp (hz.const_smul (J.σ l))

#print axioms hor_continuous_joint

/-- Each horizontal restriction is continuous. -/
lemma hor_continuous (hf : Continuous f) (l : J.ι) (u : ℝ) :
    Continuous (fun x : ℝ ↦ f (EdgeR27.point J l x u)) := by
    have hz : Continuous (fun x : ℝ ↦ hpt x (Real.exp u) (Real.exp_pos u)) := by
      apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      change Continuous (fun x : ℝ ↦ (x : ℂ) + (Real.exp u : ℂ) * Complex.I)
      fun_prop
    exact hf.comp (hz.const_smul (J.σ l))

#print axioms hor_continuous

/-- The integral over the fixed unit interval varies continuously with log-height. -/
lemma hor_integral_continuous (hf : Continuous f) (l : J.ι) :
    Continuous (fun u : ℝ ↦ ∫ x in GeoR29.left..GeoR29.right, f (EdgeR27.point J l x u)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun u x : ℝ ↦ f (EdgeR27.point J l x u))
    (hor_continuous_joint J hf l) GeoR29.left GeoR29.right

#print axioms hor_integral_continuous

end Lemma42
end R29
end GoldbachBelowTwo.Hydra051.Independent
