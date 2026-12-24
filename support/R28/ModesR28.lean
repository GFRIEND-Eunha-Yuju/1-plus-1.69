import Z28U33
import Z28U34
import Z28U35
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
namespace ModesR28
open SeriesR28
theorem equation (r : ℤ → ℂ) (t : ℝ) (ht : 0 ≤ t) (m : ℤ) (x y : ℝ) (hy : 0 < y) :
    D18.coord (SeriesR28.mode (Spatial70.amp r) (t/2) m) x y =
      ((1/4 + t^2 : ℝ) : ℂ) * SeriesR28.mode (Spatial70.amp r) (t/2) m (D18.xy x y) := by
  by_cases hm : m = 0
  · subst m
    rw [Lemma33.mode_zero]
    simp [D18.coord]
  let a := 1/4 + t^2
  have ha : 0 < a := by dsimp [a]; positivity
  have ex : (fun v => SeriesR28.mode (Spatial70.amp r) (t/2) m (D18.xy v y)) =
      (fun v => (r m * R9.radial a m y) * eAdd ((m:ℝ)*v)) :=
    funext fun v => Lemma33.mode_eq r t ht m hm v y hy
  have ey : (fun v => SeriesR28.mode (Spatial70.amp r) (t/2) m (D18.xy x v)) =ᶠ[𝓝 y]
      (fun v => (r m * R9.radial a m v) * eAdd ((m:ℝ)*x)) := by
    filter_upwards [lt_mem_nhds hy] with v hv
    exact Lemma33.mode_eq r t ht m hm x v hv
  unfold D18.coord
  rw [ex, Lemma34.phase_const, ey.deriv.deriv_eq, Lemma35.radial_const a ha m hm _ _ y hy,
      Lemma33.mode_eq r t ht m hm x y hy]
  exact Lemma35.spectral_factor a m _ _ _ y hy
#print axioms equation
end ModesR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
