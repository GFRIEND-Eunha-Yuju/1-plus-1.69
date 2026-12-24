import GateR40
import Z40U14
import Z40U15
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
namespace CompleteR40
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open KernelR40 HalfR40 PerpR40 R26.MixR26
variable {G : ℍ → ℂ}

theorem constant (h : LowerR32.Complete (incident q)) (hg : Silent q o G) :
    ∃ a : ℂ, ∀ᵐ z ∂areaAt q, G z = a := by
  cases o
  · have hy : ∀ U, CuspR25.Smooth q U →
        (∫ z, U z * conj (conj (G z)) ∂areaAt q) = 0 := by
      intro U hu
      have hh := congrArg (starRingEnd ℂ) (hg.cusp _ (CuspR25.conjugate hu))
      rw [← integral_conj,map_zero] at hh
      simpa only [map_mul,starRingEnd_self_apply] using hh
    have hw : ∀ (b : ℝ → (incident q).ι → ℂ) S, Band S → Global b →
        (∫ z, SpectrumR25.wave (incident q) b S z * conj (conj (G z)) ∂areaAt q) = 0 := by
      intro b S hs hb
      obtain ⟨seg,sub,sq⟩ := Lemma15.reflected_wave (J:=incident q) b hs hb
      exact Lemma15.reflected_zero (J:=incident q) G b S (hg.waves _ seg sub sq)
    obtain ⟨a,ha⟩ := h (fun z => conj (G z)) hg.auto.two.star hy hw
    refine ⟨conj a,?_⟩
    filter_upwards [ha] with z hz
    simpa using congrArg (starRingEnd ℂ) hz
  · exact h G hg.auto.two hg.cusp (fun b S hs hb =>
      hg.waves b hs.seg (ScatterR26.positive hs) (fun j => (hb j).restrict _))

theorem first (h : LowerR32.Complete (incident q)) (hg : Silent q o G) :
    GateR40.vanishes q false 1 G := by
  obtain ⟨a,ha⟩ := constant h hg
  exact (FirstR40.separates one_pos hg.auto).mp fun F hf =>
    Lemma14.const_annihilates G _ (Space23.seed q false one_pos hf) a ha

theorem project (h : LowerR32.Complete (incident q)) (hj : A.J = incident q)
    (hx : Space23.Good q X) (hk : Small24.CompactMod q X) (ho : Ortho A) (o : Bool) :
    ⇑(proj hx ho o) =ᵐ[areaAt q] X := by
  obtain ⟨G,hg,he⟩ := KernelR40.realize hj hx hk ho o
  obtain ⟨a,ha⟩ := constant h hg
  exact Lemma14.close_const X hx _ (Lp.memLp (proj hx ho o))
    ((PerpR40.member hj hx hk ho o).project ho hx) a (he.symm.trans ha)

theorem sufficient (h : ∀ (q : ℕ) [NeZero q], LowerR32.Complete (incident q)) : GateR40.Law :=
  fun q _ _ _ _ _ hg => Or.inl (first (h q) hg)

#print axioms constant
#print axioms first
#print axioms project
#print axioms sufficient
end CompleteR40
end R40
end GoldbachBelowTwo.Hydra051.Independent
