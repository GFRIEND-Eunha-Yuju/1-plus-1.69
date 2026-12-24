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
namespace Lemma15
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

open R26.MixR26
variable {q : ℕ} [NeZero q] {J : Incident q}

/-- Reflection sends a positive band and its coefficients to a negative spectral test. -/
theorem reflected_wave (b : ℝ → J.ι → ℂ) {S : Set ℝ} (hs : Band S) (hb : Global b) :
    SpectrumR25.segment (MirrorR25.rev S) ∧
    MirrorR25.rev S ⊆ SpectrumR25.side false ∧
    SpectrumR25.Sq (MirrorR25.rev S) (MirrorR25.flip b) := by
  obtain ⟨hseg, hside⟩ := RevDenseR25.bound_flip hs.seg (ScatterR26.positive hs)
  refine ⟨hseg, hside, fun j ↦ ?_⟩
  exact (R25.Lemma22.flip_mem (fun t ↦ b t j) (hb j)).mono_measure Measure.restrict_le_self

/-- Conjugating the reflected pairing gives orthogonality against the conjugate of G. -/
theorem reflected_zero (G : ℍ → ℂ) (b : ℝ → J.ι → ℂ) (S : Set ℝ)
    (ho : (∫ z, SpectrumR25.wave J (MirrorR25.flip b) (MirrorR25.rev S) z *
      conj (G z) ∂areaAt q) = 0) :
    (∫ z, SpectrumR25.wave J b S z * conj (conj (G z)) ∂areaAt q) = 0 := by
  have hc := congrArg (starRingEnd ℂ) ho
  rw [← integral_conj, map_zero] at hc
  simpa only [MirrorR25.wave_rev, map_mul, starRingEnd_self_apply] using hc

#print axioms reflected_wave
#print axioms reflected_zero

end Lemma15
end R40
end GoldbachBelowTwo.Hydra051.Independent
