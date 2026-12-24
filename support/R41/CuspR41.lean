import CoeffR41
import Z41U14
import Z41U15
import Z41U16
import Z41U17
import Z41U20
import PublishedR40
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
namespace R41
open R40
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
namespace CuspR41
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

variable {G : ℍ → ℂ}

def Regular (G : ℍ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ (G ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im}

theorem translate (J : Incident q) (hi : Space23.invariant q G) (τ : SL2R)
    (ht : IsScalingMatrix q τ) :
    ∃ j, ∀ y : ℝ, ∀ hy : 0 < y, (∫ x : ℝ in 0..1, G (τ • hpt x y hy)) =
      ∫ x : ℝ in 0..1, G (J.σ j • hpt x y hy) := by
  obtain ⟨j,h⟩ := Lemma16.all_cusps J τ ht
  exact ⟨j,Lemma15.change (J.hs j) hi (Lemma14.shift (J.hs j) ht h hi)⟩

theorem all (hj : A.J = incident q) (hg : KernelR40.Silent q o G)
    (hk : Small24.CompactMod q G) (hc : Continuous G) (σ : SL2R)
    (hσ : IsScalingMatrix q σ) (y : ℝ) (hy : 0 < y) :
    (∫ x : ℝ in 0..1, G (σ • hpt x y hy)) = 0 := by
  obtain ⟨j,he⟩ := translate A.J hg.auto.inv σ hσ
  exact (he y hy).trans (CoeffR41.pointwise hj hg hk hc j y hy)

theorem smooth (hj : A.J = incident q) (hg : KernelR40.Silent q o G)
    (hk : Small24.CompactMod q G) (hs : Regular G) : CuspR25.Smooth q G := by
  obtain ⟨hc,hb⟩ := Lemma20.bdd hs hg.auto.inv hk
  refine ⟨hs,?_,hb,hg.auto.two,all hj hg hk hc⟩
  intro γ hγ z
  exact hg.auto.inv _ (Cast22.to_real hγ) z

theorem zero (C : Spatial.CuspBasis q) (hg : KernelR40.Silent q o G)
    (hk : Small24.CompactMod q G) (hs : Regular G) :
    G =ᵐ[areaAt q] (0 : ℍ → ℂ) := by
  obtain ⟨A,_,hj,_⟩ := FrameR36.obtain_frame C
  exact Lemma17.null hg (smooth hj hg hk hs)

#print axioms translate
#print axioms all
#print axioms smooth
#print axioms zero

end CuspR41
end R41
end GoldbachBelowTwo.Hydra051.Independent
