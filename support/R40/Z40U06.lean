import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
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
namespace R40
open R39
open R38
open R37
open R36
open R35
open R34
open R33
open R32 R31
open R30
open R29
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
namespace Lemma06
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The discrete part plus the wave on either chosen half-line converges strongly. -/
theorem half_converges {q : ℕ} [NeZero q] (A : Frame q true) {X : ℍ → ℂ}
    (hx : Space23.Good q X) (ho : ∀ o, SpectrumR25.Orthogonal A o) (o : Bool) :
    ∃ Z : Lp ℂ 2 (areaAt q), LimitR38.Converges q
      (fun N ↦ SpectrumR25.series A (BisectR25.left A.C X) N (BisectR25.reflected A.J X)
        (WavesR38.box N ∩ SpectrumR25.side o)) Z := by
  obtain ⟨hd, he, _⟩ := UpperR25.upper A hx ho
  have hs : Summable (fun i ↦ ‖BisectR25.left A.C X i‖ ^ 2) := by
    simpa only [BisectR25.left, Complex.norm_conj] using hd
  have hb : ∀ j, MemLp (fun t ↦ BisectR25.reflected A.J X t j) 2 volume :=
    fun j ↦ (he j).star
  obtain ⟨f, hf⟩ := IncrementR38.disc A.C _ hs
  obtain ⟨g, hg⟩ := WavesR38.cauchy (ho o) _ hb
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete (hf.add hg)
  exact ⟨Z, fun n ↦ (f n).add (g n), hZ⟩

/-- The strong limit for a fixed side is unique in the spatial L² space. -/
theorem half_converges_unique {q : ℕ} [NeZero q] (A : Frame q true) {X : ℍ → ℂ}
    (hx : Space23.Good q X) (ho : ∀ o, SpectrumR25.Orthogonal A o) (o : Bool) :
    ∃! Z : Lp ℂ 2 (areaAt q), LimitR38.Converges q
      (fun N ↦ SpectrumR25.series A (BisectR25.left A.C X) N (BisectR25.reflected A.J X)
        (WavesR38.box N ∩ SpectrumR25.side o)) Z := by
  obtain ⟨Z, hZ⟩ := half_converges A hx ho o
  exact ⟨Z, hZ, fun _ h ↦ LimitR38.unique h hZ⟩

#print axioms half_converges
#print axioms half_converges_unique

end Lemma06
end R40
end GoldbachBelowTwo.Hydra051.Independent
