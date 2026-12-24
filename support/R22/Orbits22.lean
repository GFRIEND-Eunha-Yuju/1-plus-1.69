import Block22
import Reduce22
import Measure22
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
namespace R22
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
namespace Orbits22
theorem orbits (q : ℕ) [NeZero q] (n : ℕ) (hn : 0 < n) : DI21.Orbits q n := by
  intro F H hf hh
  exact (Strip22.pairing hn hf hh).trans (Reduce22.vertical_reduce hn hf hh
    (fun _ hy h => Block22.slice hn hf hy h))

theorem geometry : Push21.Geometry :=
  fun q _ => ⟨Measure22.law q,fun n hn => orbits q n hn⟩

theorem full_geometry : DI21.Geometry :=
  Surface21.geometry (Push21.geometry geometry)

theorem minus (d : DI21.Spectral) : Frames21.Row true := Push21.minus d geometry

#print axioms orbits
#print axioms geometry
#print axioms full_geometry
#print axioms minus
end Orbits22
end R22
end GoldbachBelowTwo.Hydra051.Independent
