import CoordR28
import NormalR28
import Z28U38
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
namespace CommuteR28
open SeriesR28 Lemma26 CoordR28
theorem commute {c : Coef} (h : Rapid c) (t x y : ℝ) (hy : 0 < y) :
    D18.coord (profile c t) x y =
      ∑' m, D18.coord (SeriesR28.mode c t m) x y := by
  let z := D18.xy x y
  have hz : 0 < z.im := by simpa [z,D18.xy] using hy
  let A := fun m => atom (cx (cx c)) t 0 m z
  let B := fun m => atom c t 0 m z
  let C := fun m => atom (cy c) t 1 m z
  let D := fun m => atom (cy (cy c)) t 2 m z
  have hx := rapid_cx h
  have hv := rapid_cy h
  have F := project _ _ _ _ _ _ _ (NormalR28.der h t 0)
    (NormalR28.der hx t 0) (NormalR28.der hv t 1) x y hy
  have M (m : ℤ) := project _ _ _ _ _ _ _ (Lemma28.atom_der h t 0 m)
    (Lemma28.atom_der hx t 0 m) (Lemma28.atom_der hv t 1 m) x y hy
  have sA : Summable A := NormalR28.abs_sum (rapid_cx hx) t 0 z hz
  have sB : Summable B := NormalR28.abs_sum h t 0 z hz
  have sC : Summable C := NormalR28.abs_sum hv t 1 z hz
  have sD : Summable D := NormalR28.abs_sum (rapid_cy hv) t 2 z hz
  refine F.trans (Eq.trans ?_ (tsum_congr fun m => (M m).symm))
  exact (Lemma38.linear_sum A B C D (-(y:ℂ)^2) (R y) (deriv (deriv R) y)
    (deriv R y) sA sB sC sD).2.symm
#print axioms commute
end CommuteR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
