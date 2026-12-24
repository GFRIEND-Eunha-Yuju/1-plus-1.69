import SeriesR28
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
namespace R28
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
namespace Lemma35
open SeriesR28 EKLimit

lemma radial_const (a : ℝ) (ha : 0 < a) (m : ℤ) (hm : m ≠ 0) (c d : ℂ) (y : ℝ)
    (hy : 0 < y) :
    deriv (deriv (fun u : ℝ ↦ (c * R9.radial a m u) * d)) y =
      (c * (R9.pot a m y * R9.radial a m y)) * d := by
  have h := R9.Radial.equation_row ha hm
  have hd : deriv (fun u : ℝ ↦ (c * R9.radial a m u) * d) =ᶠ[𝓝 y]
      fun u ↦ (c * deriv (R9.radial a m) u) * d := by
    filter_upwards [Ioi_mem_nhds hy] with u hu
    exact (((h u hu).1.const_mul c).mul_const d).deriv
  exact ((((h y hy).2.const_mul c).mul_const d).congr_of_eventuallyEq hd).deriv

#print axioms radial_const

lemma spectral_factor (a : ℝ) (m : ℤ) (c d e : ℂ) (y : ℝ) (hy : 0 < y) :
    -(y : ℂ)^2 * ((c * e) * (-((R9.frequency m : ℂ)^2) * d) +
      (c * (R9.pot a m y * e)) * d) = (a : ℂ) * ((c * e) * d) := by
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  unfold R9.pot
  field_simp
  ring

#print axioms spectral_factor

end Lemma35
end R28
end GoldbachBelowTwo.Hydra051.Independent
