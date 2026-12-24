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
namespace R39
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
namespace Lemma06
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem twisted_meas (q : ℕ) [NeZero q] (b : Bool) (n : ℕ)
    {f : ℍ → ℂ} {F : ℝ → ℂ} (hf : FoldPairs.test F) (hm : Measurable f) :
    Measurable (Unfold23.twisted q b n f F) := by
  have hc : Continuous (fun z : ℍ => Period21.chart q b • z) := by fun_prop
  have hw := (Unfold23.cont (b := b) (n := n) (f := fun _ => 1) q hf continuous_const).measurable
  change Measurable (fun z : ℍ => (1 : ℂ) *
    conj (Cell29.G (Period21.shape F n b) (Kuz.signed b n) z)) at hw
  simp only [one_mul] at hw
  exact (hm.comp hc.measurable).mul hw

#print axioms twisted_meas

theorem hor_meas (q : ℕ) [NeZero q] (b : Bool) (n : ℕ)
    {f : ℍ → ℂ} (hm : Measurable f) :
    Measurable (Reading23.hor q b n f) := by
  have ho : Measurable (fun z : ℂ => UpperHalfPlane.ofComplex z) := by
    apply UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
    have he : UpperHalfPlane.coe ∘ (fun z : ℂ => UpperHalfPlane.ofComplex z) =
        fun z => if 0 < z.im then z else (UpperHalfPlane.ofComplex 0 : ℂ) := by
      funext z
      simp only [Function.comp_apply]
      split_ifs with hz
      · rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      · rw [UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos (le_of_not_gt hz)
          (show (0 : ℂ).im ≤ 0 by simp)]
    rw [he]
    exact Measurable.ite (measurableSet_lt measurable_const Complex.continuous_im.measurable)
      measurable_id measurable_const
  have hp : Measurable (fun p : ℝ × ℝ => Strip22.point p.1 p.2) := by
    have h : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) := by fun_prop
    exact ho.comp h.measurable
  have hc : Continuous (fun z : ℍ => Period21.chart q b • z) := by fun_prop
  have he : Continuous (fun p : ℝ × ℝ => eAdd (-(Kuz.signed b n : ℝ) * p.1)) := by
    unfold eAdd
    fun_prop
  have hi : Measurable (fun p : ℝ × ℝ =>
      f (Period21.chart q b • Strip22.point p.1 p.2) * eAdd (-(Kuz.signed b n : ℝ) * p.1)) :=
    (hm.comp (hc.measurable.comp hp)).mul he.measurable
  exact (hi.stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ico (0 : ℝ) 1))).measurable

#print axioms hor_meas

end Lemma06
end R39
end GoldbachBelowTwo.Hydra051.Independent
