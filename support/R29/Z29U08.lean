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
namespace Lemma08

open GeoR29 (base slope z cap capT)

theorem capDer {X W : ℂ → ℂ} (hX : ContDiffOn ℝ ∞ X D18.U) (hW : ContDiffOn ℝ ∞ W D18.U)
    (Y x t : ℝ) (hp : 0 < (z Y x t).im) :
    HasDerivAt (fun r ↦ cap X W Y x r) (capT X W Y x t) t := by
  have hy : HasDerivAt (GeoR29.y Y x) (Y - base x) t := by
    simpa only [mul_one] using!
      ((hasDerivAt_id' t).const_mul (Y - base x)).const_add (base x)
  have hz : HasDerivAt (z Y x) ((Y - base x) • Complex.I) t := by
    simpa only [Complex.real_smul] using! (hy.ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
  have hu : z Y x t ∈ D18.U := hp
  have hG (G : ℂ → ℂ) (h : ContDiffOn ℝ ∞ G D18.U) :
      HasDerivAt (fun r ↦ G (z Y x r))
        (((Y - base x : ℝ) : ℂ) * PlaneR28.dir Complex.I G (z Y x t)) t := by
    have hf := ((h.contDiffAt (D18.openU.mem_nhds hu)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hz
    rw [map_smul, Complex.real_smul] at hf
    exact hf
  have hc : HasDerivAt (fun r : ℝ ↦ (((1 - r) * slope x : ℝ) : ℂ)) (-(slope x : ℂ)) t := by
    simpa only [neg_one_mul, Complex.ofReal_neg] using
      (((hasDerivAt_id' t).const_sub 1).mul_const (slope x)).ofReal_comp
  refine ((hG W hW).sub (hc.mul (hG X hX))).congr_deriv ?_
  unfold capT
  ring

#print axioms capDer

end Lemma08
end R29
end GoldbachBelowTwo.Hydra051.Independent
