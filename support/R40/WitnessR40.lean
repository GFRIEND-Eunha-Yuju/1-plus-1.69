import GateR40
import Z40U14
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
namespace WitnessR40
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open KernelR40 GateR40 HalfR40 PerpR40
variable {n : ℕ}

def missed (q : ℕ) [NeZero q] (b : Bool) (n : ℕ) (G : ℍ → ℂ) : Prop :=
  ∃ F, FoldPairs.test F ∧ Reading23.pairing q G (Period21.series q n b F) ≠ 0

theorem failed (hn : 0 < n) (h : ¬ GateR40.Either q n) :
    ∃ o G, Silent q o G ∧ missed q false 1 G ∧ missed q true n G ∧
      (¬ ∃ a : ℂ, ∀ᵐ z ∂areaAt q, G z = a) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ U, CuspR25.Smooth q U →
        ε ≤ ∫ z, ‖U z - G z‖^2 ∂areaAt q := by
  unfold GateR40.Either at h
  obtain ⟨o,ho⟩ := not_forall.mp h
  obtain ⟨G,hg⟩ := not_forall.mp ho
  have hs := (not_imp.mp hg).1
  obtain ⟨h1,h2⟩ := not_or.mp (not_imp.mp hg).2
  have m1 : missed q false 1 G := by
    obtain ⟨F,hF⟩ := not_forall.mp (mt (FirstR40.separates one_pos hs.auto).mp h1)
    exact ⟨F,not_imp.mp hF⟩
  have m2 : missed q true n G := by
    obtain ⟨H,hH⟩ := not_forall.mp (mt (DistR39.separates hn hs.auto).mp h2)
    exact ⟨H,not_imp.mp hH⟩
  have nc : ¬ ∃ a : ℂ, ∀ᵐ z ∂areaAt q, G z = a := by
    rintro ⟨a,ha⟩
    obtain ⟨F,hf,ne⟩ := m1
    exact ne (Lemma14.const_annihilates G _ (Space23.seed q false one_pos hf) a ha)
  refine ⟨o,G,hs,m1,m2,nc,?_⟩
  by_contra! he
  exact nc ⟨0,KernelR40.smooth_approx hs he⟩

theorem counterexample (p : R37.Lemma18.Available) (h : ¬ CancelR38.Law) :
    ∃ (q : ℕ) (_inst : NeZero q) (n : ℕ), 0 < n ∧ ∃ o G, Silent q o G ∧
      missed q false 1 G ∧ missed q true n G := by
  have hn : ¬ GateR40.Law := fun d => h (GateR40.cancel d p)
  unfold GateR40.Law at hn
  obtain ⟨q,hq⟩ := not_forall.mp hn
  obtain ⟨inst,hi⟩ := not_forall.mp hq
  letI : NeZero q := inst
  obtain ⟨n,hh⟩ := not_forall.mp hi
  obtain ⟨hn0,hf⟩ := not_imp.mp hh
  obtain ⟨o,G,hs,m1,m2,_⟩ := failed hn0 hf
  exact ⟨q,inst,n,hn0,o,G,hs,m1,m2⟩

#print axioms failed
#print axioms counterexample
end WitnessR40
end R40
end GoldbachBelowTwo.Hydra051.Independent
