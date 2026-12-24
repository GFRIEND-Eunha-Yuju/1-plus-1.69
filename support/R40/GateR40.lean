import CrossR40
import FirstR40
import BestR40
import KernelR40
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
namespace GateR40
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open KernelR40 HalfR40 PerpR40
def vanishes (q : ℕ) [NeZero q] (b : Bool) (n : ℕ) (G : ℍ → ℂ) : Prop :=
  ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), Reading23.hor q b n G y = 0

def Either (q : ℕ) [NeZero q] (n : ℕ) : Prop :=
  ∀ o G, Silent q o G → vanishes q false 1 G ∨ vanishes q true n G

def Law : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n → Either q n

theorem flip {G U : ℍ → ℂ}
    (h : (∫ z, G z * conj (U z) ∂areaAt q) = 0) :
    (∫ z, U z * conj (G z) ∂areaAt q) = 0 := by
  apply (starRingEnd ℂ).injective
  rw [map_zero,← integral_conj]
  simpa only [map_mul,starRingEnd_self_apply,mul_comm] using h

theorem reduce (hj : A.J = incident q) (ho : Ortho A) (o : Bool) {n : ℕ} (hn : 0 < n)
    (d : Either q n) (hf : FoldPairs.test F) (hh : FoldPairs.test H) :
    (∫ z, HalfR40.rem (Space23.seed q false one_pos hf) ho o z *
      conj (Period21.series q n true H z) ∂areaAt q) = 0 := by
  have hx := Space23.seed q false one_pos hf
  have hk := (Small24.seed q false one_pos hf).2
  obtain ⟨G,hg,he⟩ := KernelR40.realize hj hx hk ho o
  have tr (U : ℍ → ℂ) (h : Reading23.pairing q G U = 0) :
      (∫ z, HalfR40.rem hx ho o z * conj (U z) ∂areaAt q) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [he] with z e0
    rw [e0]
  rcases d o G hg with h | h
  · have hp := tr _ ((FirstR40.separates one_pos hg.auto).mpr h F hf)
    have e0 := BestR40.restore hj hx hk ho o (flip hp)
    apply integral_eq_zero_of_ae
    filter_upwards [e0] with z hz
    simp only [HalfR40.rem,hz,sub_self,zero_mul,Pi.zero_apply]
  · exact tr _ ((DistR39.separates hn hg.auto).mpr h H hh)

theorem cancel (d : Law) (p : R37.Lemma18.Available) : CancelR38.Law := by
  have D := (R37.Lemma18.bases p).some
  intro q _ n hn
  obtain ⟨A,_,hj,ho⟩ := FrameR36.obtain_frame (D q)
  refine ⟨A.C,fun F hf H hh => ?_⟩
  rw [CrossR40.residual hj (Space23.seed q false one_pos hf) (Small24.seed q false one_pos hf).2
    (Space23.seed q true hn hh) ho]
  have h (o : Bool) := (CrossR40.reduce hj (Space23.seed q false one_pos hf)
    (Small24.seed q false one_pos hf).2 (Space23.seed q true hn hh) ho o).symm.trans
      (reduce hj ho o hn (d q n hn) hf hh)
  rw [h true,h false,add_zero,zero_div]

#print axioms flip
#print axioms reduce
#print axioms cancel
end GateR40
end R40
end GoldbachBelowTwo.Hydra051.Independent
