import Z40U08
import Z40U11
import TestR40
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
namespace PerpR40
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

structure Perp (A : Frame q true) (o : Bool) (G : ℍ → ℂ) : Prop where
  two : MemLp G 2 (areaAt q)
  cusp : ∀ i, (∫ z, A.C.form i z * conj (G z) ∂areaAt q) = 0
  wave : ∀ (b : ℝ → A.J.ι → ℂ) {S : Set ℝ}, segment S → S ⊆ side o → Sq S b →
    (∫ z, SpectrumR25.wave A.J b S z * conj (G z) ∂areaAt q) = 0

theorem cusp (hx : Space23.Good q X) (ho : Ortho A) (o : Bool) (i : ℕ) :
    (∫ z, A.C.form i z * conj (HalfR40.rem hx ho o z) ∂areaAt q) = 0 := by
  apply R39.Lemma15.resid _ X (R25.Lemma07.cusp_L2 A.C i) hx.two (proj hx ho o)
  apply R39.Lemma15.eventual_pair _ _ (HalfR40.conv hx ho o) _ (R25.Lemma07.cusp_L2 A.C i)
  filter_upwards [eventually_gt_atTop i] with N hi
  exact Lemma08.half_basis A hx ho o hi

theorem member (hj : A.J = incident q) (hx : Space23.Good q X)
    (hk : Small24.CompactMod q X) (ho : Ortho A) (o : Bool) :
    Perp A o (HalfR40.rem hx ho o) :=
  ⟨HalfR40.mem hx ho o,cusp hx ho o,
    fun b _ hs ht hb => TestR40.waves hj hx hk ho b hs ht hb⟩

variable {G : ℍ → ℂ}
theorem Perp.smooth (h : Perp A o G) (hy : CuspR25.Smooth q Y) :
    (∫ z, Y z * conj (G z) ∂areaAt q) = 0 :=
  CuspOrtR25.smooth_pair A.C hy h.two h.cusp

theorem Perp.sections (h : Perp A o G) (ho : Ortho A)
    (a : ℕ → ℂ) (N : ℕ) (b : ℝ → A.J.ι → ℂ)
    (hs : segment S) (ht : S ⊆ side o) (hb : Sq S b) :
    (∫ z, SpectrumR25.series A a N b S z * conj (G z) ∂areaAt q) = 0 :=
  Lemma11.orth_series (ho o) G h.two h.cusp a N b hs ht hb (h.wave b hs ht hb)

theorem Perp.project (h : Perp A o G) (ho : Ortho A) (hy : Space23.Good q Y) :
    (∫ z, proj hy ho o z * conj (G z) ∂areaAt q) = 0 := by
  refine Lemma11.orth_limit _ _ (HalfR40.conv hy ho o) _ h.two (fun N => ?_)
  exact h.sections ho _ N _ (HalfR40.seg N o) inter_subset_right (HalfR40.sq hy ho _)

#print axioms cusp
#print axioms member
#print axioms Perp.smooth
#print axioms Perp.sections
#print axioms Perp.project
end PerpR40
end R40
end GoldbachBelowTwo.Hydra051.Independent
