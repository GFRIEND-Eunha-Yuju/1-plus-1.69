import Z40U02
import Z40U03
import Z40U04
import Z40U05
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
namespace PolarR40
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

theorem isometry (ho : SpectrumR25.Orthogonal A o)
    (b c : ℝ → A.J.ι → ℂ) (hs : segment S) (ht : S ⊆ side o)
    (hb : Sq S b) (hc : Sq S c) :
    (∫ z, SpectrumR25.wave A.J c S z * conj (SpectrumR25.wave A.J b S z) ∂areaAt q) =
      (SpectrumR25.factor:ℂ) * (∫ t in S, ∑ j, c t j * conj (b t j)) := by
  have B := ho.packet b S hs ht hb
  have C := ho.packet c S hs ht hc
  apply Lemma03.polar _ _ (Parse23.mass q (SpectrumR25.wave A.J b S))
    (Parse23.mass q (SpectrumR25.wave A.J c S))
  intro r
  have h := (ho.packet _ S hs ht (Lemma02.sq_add b c hb hc r)).2.2.1
  have e := Lemma02.wave_add ho b c hs ht hb hc r
  rw [← Lemma03.mass_add q _ _ B.2.1 C.2.1 r]
  have d : Parse23.mass q (fun z => SpectrumR25.wave A.J b S z + r*SpectrumR25.wave A.J c S z) =
      SpectrumR25.factor * ∫ t in S, energy (fun t j => b t j + r * c t j) t := by
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [e] with z hz
    rw [hz]
  rw [d,Lemma04.energy_add b c hb hc r]
  unfold Parse23.mass
  rw [B.2.2.1,C.2.2.1]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem nested (ho : SpectrumR25.Orthogonal A o)
    (b c : ℝ → A.J.ι → ℂ) (ht : segment T) (ht' : T ⊆ side o)
    (hs : MeasurableSet S) (h : S ⊆ T) (hb : Sq T b) (hc : Sq S c) :
    (∫ z, SpectrumR25.wave A.J c S z * conj (SpectrumR25.wave A.J b T z) ∂areaAt q) =
      (SpectrumR25.factor:ℂ) * (∫ t in S, ∑ j, c t j * conj (b t j)) := by
  obtain ⟨hm,he⟩ := Lemma05.wave_cut ho c ht ht' hs h hc
  rw [← he,isometry ho _ _ ht ht' hb hm]
  exact congrArg ((SpectrumR25.factor:ℂ) * ·)
    (Lemma05.cut_integral (A:=A) c (fun t j => conj (b t j)) hs h)

#print axioms isometry
#print axioms nested
end PolarR40
end R40
end GoldbachBelowTwo.Hydra051.Independent
