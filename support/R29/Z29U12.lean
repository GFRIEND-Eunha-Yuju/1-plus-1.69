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
namespace Lemma12
theorem one_neg {F G F₁ G₁ : ℂ → ℂ} {z z₁ : ℂ}
    (hF : F z = F₁ z₁) (hG : G z = G₁ z₁)
    (hdF : fderiv ℝ F z z = -fderiv ℝ F₁ z₁ z₁)
    (hdG : fderiv ℝ G z z = -fderiv ℝ G₁ z₁ z₁) :
    WeakR28.one F G z z = -WeakR28.one F₁ G₁ z₁ z₁ := by
  unfold WeakR28.one PlaneR28.dir
  rw [hF, hG, hdF, hdG, map_neg]
  ring

#print axioms one_neg

theorem radial (F G : ℂ → ℂ) (x y : ℝ) (hy : 0 < y) :
    let z := D18.xy x y
    WeakR28.one F G Complex.I z - ((-x / y : ℝ) : ℂ) * WeakR28.one F G 1 z =
      WeakR28.one F G z z / (y : ℂ) := by
  intro z
  have hxy : z = x • (1 : ℂ) + y • Complex.I := by
    simp only [z, D18.xy, Complex.real_smul, mul_one]
  have hlin (w : ℂ) : WeakR28.one F G z w =
      (x : ℂ) * WeakR28.one F G 1 w + (y : ℂ) * WeakR28.one F G Complex.I w := by
    rw [hxy]
    unfold WeakR28.one PlaneR28.dir
    simp only [map_add, map_smul]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [hlin z, Complex.ofReal_div, Complex.ofReal_neg]
  field_simp
  ring

#print axioms radial

end Lemma12
end R29
end GoldbachBelowTwo.Hydra051.Independent
