import HalfR40
import PolarR40
import Z40U07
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
namespace TestR40
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open HalfR40

theorem exact_on (hx : Space23.Good q X) (ho : Ortho A)
    (b : ℝ → A.J.ι → ℂ) (hs : segment S) (ht : S ⊆ side o) (hb : Sq S b)
    (N : ℕ) (hN : S ⊆ WavesR38.box N ∩ side o) :
    (∫ z, SpectrumR25.wave A.J b S z * conj (sectionAt A X o N z) ∂areaAt q) =
      (SpectrumR25.factor:ℂ) * (∫ t in S, ∑ j, b t j * Columns23.e A.J X t j) := by
  have hw := ((ho o).packet _ _ (HalfR40.seg N o) inter_subset_right (HalfR40.sq hx ho _)).2.1
  refine (Lemma07.wave_series (ho o) (BisectR25.left A.C X) N b hs ht hb _ hw).trans ?_
  have hh := PolarR40.nested (ho o) (reflected A.J X) b (HalfR40.seg N o)
    inter_subset_right hs.1 hN (HalfR40.sq hx ho _) hb
  simpa [reflected] using hh

theorem reproduce (hj : A.J = incident q) (hx : Space23.Good q X)
    (hk : Small24.CompactMod q X) (ho : Ortho A)
    (b : ℝ → A.J.ι → ℂ) (hs : segment S) (ht : S ⊆ side o) (hb : Sq S b) :
    (∫ z, SpectrumR25.wave A.J b S z * conj (proj hx ho o z) ∂areaAt q) =
      ∫ z, SpectrumR25.wave A.J b S z * conj (X z) ∂areaAt q := by
  apply R39.Lemma15.eventual_pair _ _ (HalfR40.conv hx ho o) _
    ((ho o).packet b S hs ht hb).2.1
  filter_upwards [HalfR40.sub hs ht] with N hN
  exact (exact_on hx ho b hs ht hb N hN).trans (wave_pair hj hx hk b hs hb).symm

theorem waves (hj : A.J = incident q) (hx : Space23.Good q X)
    (hk : Small24.CompactMod q X) (ho : Ortho A)
    (b : ℝ → A.J.ι → ℂ) (hs : segment S) (ht : S ⊆ side o) (hb : Sq S b) :
    (∫ z, SpectrumR25.wave A.J b S z * conj (HalfR40.rem hx ho o z) ∂areaAt q) = 0 :=
  R39.Lemma15.resid _ X ((ho o).packet b S hs ht hb).2.1 hx.two _
    (reproduce hj hx hk ho b hs ht hb)

#print axioms exact_on
#print axioms reproduce
#print axioms waves
end TestR40
end R40
end GoldbachBelowTwo.Hydra051.Independent
