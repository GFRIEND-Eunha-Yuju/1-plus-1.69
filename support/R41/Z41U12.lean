import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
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
namespace R41
open R40
open R39
open R38
open R37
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
namespace Lemma12
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- At positive height the conjugated strip integral equals the conjugate interval mean. -/
theorem mean (σ : SL2R) (G : ℍ → ℂ) (y : ℝ) (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, conj (G (σ • Strip22.point x y))) =
      conj (∫ x : ℝ in 0..1, G (σ • hpt x y hy)) := by
  have hp (x : ℝ) : Strip22.point x y = hpt x y hy := by
    have h : 0 < ((x : ℂ) + y * Complex.I).im := by simpa using hy
    exact UpperHalfPlane.ofComplex_apply_of_im_pos h
  simp_rw [hp]
  rw [integral_Ico_eq_integral_Ioc, integral_conj, intervalIntegral.integral_of_le zero_le_one]

/-- The conjugated strip mean of a continuous function varies continuously at positive heights. -/
theorem cont (σ : SL2R) (G : ℍ → ℂ) (hg : Continuous G) (y : ℝ) (hy : 0 < y) :
    ContinuousAt (fun u : ℝ ↦ ∫ x in Ico (0 : ℝ) 1, conj (G (σ • Strip22.point x u))) y := by
  refine ContinuousOn.continuousAt (s := Ioi (0 : ℝ)) ?_ (Ioi_mem_nhds hy)
  rw [continuousOn_iff_continuous_domRestrict]
  let f := fun (u : Ioi (0 : ℝ)) (x : ℝ) ↦ G (σ • hpt x u.val u.property)
  have hz : Continuous (fun p : Ioi (0 : ℝ) × ℝ ↦ hpt p.2 p.1.val p.1.property) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun p : Ioi (0 : ℝ) × ℝ ↦ (p.2 : ℂ) + (p.1.val : ℂ) * Complex.I)
    fun_prop
  have hf : Continuous (Function.uncurry f) := hg.comp (hz.const_smul σ)
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf 0 1
  exact (Complex.continuous_conj.comp hi).congr fun u ↦ (mean σ G u.val u.property).symm

#print axioms mean
#print axioms cont

end Lemma12
end R41
end GoldbachBelowTwo.Hydra051.Independent
