import PerpR40
import Z40U17
import Z40U18
import Z40U19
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
namespace KernelR40
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open HalfR40 PerpR40 RepR39
variable {G : ℍ → ℂ}

def annihilates (J : Incident q) (o : Bool) (G : ℍ → ℂ) : Prop :=
  ∀ (b : ℝ → J.ι → ℂ) {S : Set ℝ}, segment S → S ⊆ side o → Sq S b →
    (∫ z, SpectrumR25.wave J b S z * conj (G z) ∂areaAt q) = 0

structure Silent (q : ℕ) [NeZero q] (o : Bool) (G : ℍ → ℂ) : Prop where
  auto : Auto q G
  cusp : ∀ U, CuspR25.Smooth q U → (∫ z, U z * conj (G z) ∂areaAt q) = 0
  waves : annihilates (incident q) o G

theorem Silent.perp (h : Silent q o G) (hj : A.J = incident q) : Perp A o G := by
  have hw : annihilates A.J o G := hj.symm ▸ h.waves
  exact ⟨h.auto.two,fun i => h.cusp _ (R37.Lemma17.smooth (A.C.eig i)),hw⟩

theorem realize (hj : A.J = incident q) (hx : Space23.Good q X) (hk : Small24.CompactMod q X)
    (ho : Ortho A) (o : Bool) :
    ∃ G, Silent q o G ∧ G =ᵐ[areaAt q] HalfR40.rem hx ho o := by
  have hc := HalfR40.conv hx ho o
  obtain ⟨hP,_⟩ := hc
  obtain ⟨G,hg,he⟩ := Lemma18.invariant_resid X hx _ _ (HalfR40.conv hx ho o)
    (fun N => ⟨Lemma17.residual_meas A hj hx o N,Lemma17.residual_auto A hj hx o N,hP N⟩)
  have hp := PerpR40.member hj hx hk ho o
  have trans (U : ℍ → ℂ) (h : (∫ z, U z * conj (HalfR40.rem hx ho o z) ∂areaAt q) = 0) :
      (∫ z, U z * conj (G z) ∂areaAt q) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [he] with z e0
    exact congrArg (fun t : ℂ => U z * conj t) e0
  refine ⟨G,⟨hg,fun U hu => trans U (hp.smooth hu),?_⟩,he⟩
  rw [← hj]
  exact fun b _ hs ht hb => trans _ (hp.wave b hs ht hb)

theorem smooth_approx (h : Silent q o G)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ U : ℍ → ℂ, CuspR25.Smooth q U ∧
      (∫ z, ‖U z - G z‖^2 ∂areaAt q) < ε) : G =ᵐ[areaAt q] 0 :=
  Lemma19.zero_of_smooth G h.auto.two hd h.cusp

#print axioms Silent.perp
#print axioms realize
#print axioms smooth_approx
end KernelR40
end R40
end GoldbachBelowTwo.Hydra051.Independent
