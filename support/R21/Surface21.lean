import DI21
import Series21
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
namespace R21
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
namespace Surface21
open R18.ClassicalTrace
variable {q : ℕ} [NeZero q]
def Unfold (q : ℕ) [NeZero q] (n : ℕ) (b : Bool) : Prop :=
  ∀ F, FoldPairs.test F →
    Integrable (Period21.diagonal q n b F) (areaAt q) ∧
    (∫ z, Period21.diagonal q n b F z ∂areaAt q) =
       ∫ u in Ioi (0:ℝ), ‖F u‖ ^ 2 / u
theorem strip {n : ℕ} {b : Bool} (h : Unfold q n b) : Period21.Strip q n b :=
  fun F hf => ⟨(Series21.measurable hf n b).aestronglyMeasurable,h F hf⟩
def Geometry : Prop := ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n →
  Unfold q 1 false ∧ Unfold q n true ∧ DI21.Orbits q n
theorem geometry (u : Geometry) : DI21.Geometry := by
  intro q _ n hn
  obtain ⟨a,b,c⟩ := u q n hn
  exact ⟨strip a,strip b,c⟩
#print axioms strip
#print axioms geometry
end Surface21
end R21
end GoldbachBelowTwo.Hydra051.Independent
