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
namespace Lemma07
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem disc_wave {q : ℕ} [NeZero q] {A : Frame q true} {o : Bool}
    (ho : SpectrumR25.Orthogonal A o) (a : ℕ → ℂ) (N : ℕ) (b : ℝ → A.J.ι → ℂ)
    {S : Set ℝ} (hs : SpectrumR25.segment S) (ht : S ⊆ SpectrumR25.side o)
    (hb : SpectrumR25.Sq S b) :
    (∫ z, SpectrumR25.wave A.J b S z * conj (SpectrumR25.disc A.C a N z) ∂areaAt q) = 0 := by
  obtain ⟨_, hw, _, horth⟩ := ho.packet b S hs ht hb
  have h : (∫ z, SpectrumR25.disc A.C a N z * conj (SpectrumR25.wave A.J b S z)
      ∂areaAt q) = 0 :=
    R25.Lemma08.orthogonal _ _ (R25.Lemma07.cusp_L2 A.C) _ hw horth a N
  have hc := congrArg (starRingEnd ℂ) h
  rw [← integral_conj, map_zero] at hc
  simpa only [map_mul, starRingEnd_self_apply, mul_comm] using hc

theorem wave_series {q : ℕ} [NeZero q] {A : Frame q true} {o : Bool}
    (ho : SpectrumR25.Orthogonal A o) (a : ℕ → ℂ) (N : ℕ) (b : ℝ → A.J.ι → ℂ)
    {S : Set ℝ} (hs : SpectrumR25.segment S) (ht : S ⊆ SpectrumR25.side o)
    (hb : SpectrumR25.Sq S b) (W : ℍ → ℂ) (hw : MemLp W 2 (areaAt q)) :
    (∫ z, SpectrumR25.wave A.J b S z * conj (SpectrumR25.disc A.C a N z + W z) ∂areaAt q) =
      ∫ z, SpectrumR25.wave A.J b S z * conj (W z) ∂areaAt q := by
  have hy := (ho.packet b S hs ht hb).2.1
  have hd : MemLp (SpectrumR25.disc A.C a N) 2 (areaAt q) :=
    (R25.Lemma07.cusp_gram A.C N a).1
  have hi : Integrable (fun z => SpectrumR25.wave A.J b S z *
      conj (SpectrumR25.disc A.C a N z)) (areaAt q) := hy.integrable_mul hd.star
  have hj : Integrable (fun z => SpectrumR25.wave A.J b S z * conj (W z)) (areaAt q) :=
    hy.integrable_mul hw.star
  simp_rw [map_add, mul_add]
  rw [integral_add hi hj, disc_wave ho a N b hs ht hb, zero_add]

#print axioms disc_wave
#print axioms wave_series

end Lemma07
end R40
end GoldbachBelowTwo.Hydra051.Independent
