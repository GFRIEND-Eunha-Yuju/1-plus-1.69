import Z40U01
import Z40U06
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
namespace HalfR40
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

abbrev Ortho (A : Frame q true) : Prop := ∀ o, SpectrumR25.Orthogonal A o

def sectionAt (A : Frame q true) (X : ℍ → ℂ) (o : Bool) (N : ℕ) :=
  SpectrumR25.series A (BisectR25.left A.C X) N (reflected A.J X)
    (WavesR38.box N ∩ side o)

def proj (hx : Space23.Good q X) (ho : Ortho A) (o : Bool) : Lp ℂ 2 (areaAt q) :=
  (Lemma06.half_converges A hx ho o).choose

def rem (hx : Space23.Good q X) (ho : Ortho A) (o : Bool) : ℍ → ℂ :=
  fun z => X z - proj hx ho o z

theorem conv (hx : Space23.Good q X) (ho : Ortho A) (o : Bool) :
    LimitR38.Converges q (sectionAt A X o) (proj hx ho o) :=
  (Lemma06.half_converges A hx ho o).choose_spec

theorem mem (hx : Space23.Good q X) (ho : Ortho A) (o : Bool) :
    MemLp (rem hx ho o) 2 (areaAt q) := hx.two.sub (Lp.memLp _)

theorem seg (N : ℕ) (o : Bool) : segment (WavesR38.box N ∩ side o) :=
  sub_segment (WavesR38.seg N) (measurableSet_Icc.inter (side_meas o)) inter_subset_left

theorem sub (hs : segment S) (ht : S ⊆ side o) :
    ∀ᶠ N in atTop, S ⊆ WavesR38.box N ∩ side o := by
  obtain ⟨M,hM⟩ := hs.2
  filter_upwards [eventually_ge_atTop M] with n hn
  exact subset_inter (hM.trans (WavesR38.mono hn)) ht

theorem sq (hx : Space23.Good q X) (ho : Ortho A) (S : Set ℝ) :
    Sq S (reflected A.J X) :=
  fun j => ((UpperR25.upper A hx ho).2.1 j).star.restrict S

theorem wave_pair (hj : A.J = incident q) (hx : Space23.Good q X)
    (hk : Small24.CompactMod q X) (b : ℝ → A.J.ι → ℂ)
    (hs : segment S) (hb : Sq S b) :
    (∫ z, SpectrumR25.wave A.J b S z * conj (X z) ∂areaAt q) =
      (SpectrumR25.factor:ℂ) * (∫ t in S, ∑ j, b t j * Columns23.e A.J X t j) := by
  have h := PairR25.cross A hx (fun _ => 0) 0 b (Lemma01.joint A hj hx hk b hs hb)
  simpa [SpectrumR25.series,SpectrumR25.disc] using h
#print axioms conv
#print axioms mem
#print axioms seg
#print axioms sub
#print axioms sq
#print axioms wave_pair
end HalfR40
end R40
end GoldbachBelowTwo.Hydra051.Independent
