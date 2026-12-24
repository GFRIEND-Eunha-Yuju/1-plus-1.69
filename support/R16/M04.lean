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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace M04
open R8

/-- At the identity chart, the continuous term is independent of the incident catalogue. -/
theorem cont (q : ℕ) [NeZero q] (J J' : Incident q) (b : Bool) {h n : ℕ}
    (hh : 0 < h) (hn : 0 < n) {f} (hf : FoldPairs.test f) :
    R13.TwoCusps.integral J false b h n f = R13.TwoCusps.integral J' false b h n f := by
  let : Finite (Review205.Seeds q) := finite_seeds (NeZero.pos q)
  let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
  rw [← R13.TwoCusps.same_integral J, ← R13.TwoCusps.same_integral J',
    R10.G13.incoming_eq R14.Proven.topa J b hh hn hf,
    R10.G13.incoming_eq R14.Proven.topa J' b hh hn hf]

#print axioms cont
end M04
end R16
end GoldbachBelowTwo.Hydra051.Independent
