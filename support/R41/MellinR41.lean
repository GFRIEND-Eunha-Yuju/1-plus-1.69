import StripR41
import Z41U11
import Z41U12
import Z41U13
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
namespace MellinR41
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open StripR41
variable {G : ℍ → ℂ} {σ : SL2R}

def mean (σ : SL2R) (G : ℍ → ℂ) (y : ℝ) :=
  ∫ x in Ico (0 : ℝ) 1, conj (G (σ • Strip22.point x y))

theorem unfolded (hm : Measurable G) (s : ℂ)
    (hi : IntegrableOn (weight σ G (s+1)) Measure22.strip) :
    mellin (mean σ G) s = ∫ z in Measure22.strip, weight σ G (s+1) z := by
  refine Eq.trans ?_ (Piece11.strip_integral _ (Lemma09.meas σ hm (s+1)) hi).symm
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (Lemma13.slice σ G s y hy).symm

theorem recover (J : Incident q) (j : J.ι) (hg : RepR39.Auto q G)
    (hi : ∀ s, Integrable (fun z ↦ J.E j z s * conj (G z)) (areaAt q))
    (hz : ∀ s, (∫ z, J.E j z s * conj (G z) ∂areaAt q) = 0) :
    IntegrableOn (mean (J.σ j) G) (Ioi (0:ℝ)) ∧
      ∀ s : ℂ, 0 < s.re → mellin (mean (J.σ j) G) s = 0 := by
  constructor
  · exact Lemma13.slice_int _ _ (strip J j hg hi ⟨1+1, by simp⟩).1
  intro s hs
  have h : 1 < (s + 1).re := by simpa using hs
  obtain ⟨hi',he⟩ := strip J j hg hi ⟨s+1,h⟩
  exact (unfolded hg.meas s hi').trans (he.symm.trans (hz _))

theorem constant_zero (σ : SL2R) (G : ℍ → ℂ) (hc : Continuous G)
    (h : IntegrableOn (mean σ G) (Ioi (0:ℝ)) ∧
      ∀ s : ℂ, 0 < s.re → mellin (mean σ G) s = 0) (y : ℝ) (hy : 0 < y) :
    (∫ x : ℝ in 0..1, G (σ • hpt x y hy)) = 0 := by
  have e := Lemma11.invert _ h.1 h.2 y hy (Lemma12.cont σ G hc y hy)
  apply (starRingEnd ℂ).injective
  rw [map_zero, ← Lemma12.mean]
  exact e

#print axioms unfolded
#print axioms recover
#print axioms constant_zero

end MellinR41
end R41
end GoldbachBelowTwo.Hydra051.Independent
