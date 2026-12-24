import CommuteR28
import ModesR28
import Z28U25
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
namespace AllModesR28
open SeriesR28
theorem eigen {t : ℝ} {r : ℤ → ℂ} {w : ℍ → ℂ} (ht : 0 ≤ t)
    (h : Sym150 (1/4+t^2) r w) :
    SmoothEigen (1/4+t^2) (profile (Spatial70.amp r) (t/2)) := by
  have hr := Lemma25.rapid_amp h (by nlinarith)
  have sm := NormalR28.smooth_profile hr (t/2)
  refine ⟨sm, (D18.eigen_xy sm _).mpr ?_⟩
  intro x y hy
  rw [CommuteR28.commute hr (t/2) x y hy]
  refine (tsum_congr (fun m => ModesR28.equation r t ht m x y hy)).trans ?_
  unfold SeriesR28.mode SeriesR28.profile total
  rw [tsum_mul_left, tsum_mul_left]
#print axioms eigen
end AllModesR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
