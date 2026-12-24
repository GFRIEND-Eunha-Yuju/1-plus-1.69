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

namespace M01

/-- The complete Maass window has the same mass in either basis at level q. -/
theorem maass (D E : Original.Bases) (q : ℕ) [NeZero q] (N n : ℕ)
    (hN : 1 ≤ N) (hn : 0 < n) :
    R15.Ranges.M D q N n = R15.Ranges.M E q N n := by
  have _ := hN -- Keep the range hypothesis in the API. Rotation holds for every cutoff.
  let A := D.atQ q
  let C := E.atQ q
  have rot := B4.rotate (Article5.atI A.toPair) (Article5.atI C.toPair) N hn
  change B4.moment A.S.F.ev A.S.F.form (mc17 (A.S.base A.H).discrete N) n =
    B4.moment C.S.F.ev C.S.F.form (mc17 (C.S.base C.H).discrete N) n at rot
  simpa only [R15.Ranges.M, B4.moment, fun i ↦ A.S.sample A.H i hn,
    fun i ↦ C.S.sample C.H i hn, R6.Sources.cosh_param] using rot

#print axioms maass

end M01
end R16
end GoldbachBelowTwo.Hydra051.Independent
