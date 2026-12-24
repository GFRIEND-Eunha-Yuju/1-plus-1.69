import DefectR36
import Z36U05
import Z36U07
import Z36U08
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
namespace R36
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
namespace FrameR36
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open DefectR36
theorem obtain_frame (C : Spatial.CuspBasis q) :
    ∃ A : Frame q true, A.C = C ∧ A.J = incident q ∧ ∀ o, SpectrumR25.Orthogonal A o := by
  obtain ⟨A,e,_,f⟩ := ClassicalTrace.realize C (hol q) (FixedR33.area q) (incident q) true
  exact ⟨A,e,f,Lemma05.orthogonal A (f.symm ▸ LowerR35.radiation q)⟩

theorem upper (C : Spatial.CuspBasis q) (hx : Space23.Good q X) :
    Energy21.energy (d C X) (e (incident q) X) (Parse23.mass q X) := by
  obtain ⟨A,ha,hj,ho⟩ := obtain_frame C
  rw [← ha,← hj]
  exact UpperR25.upper A hx ho

def AllFirst (C : Spatial.CuspBasis q) (J : Incident q) : Prop :=
  ∀ f, FoldPairs.test f → Lower C J (Period21.series q 1 false f)

theorem identity (A : Frame q true) (ho : ∀ o, SpectrumR25.Orthogonal A o)
    (h : AllFirst A.C A.J) {n : ℕ} (hn : 0 < n) (hf : FoldPairs.test F) (hh : FoldPairs.test H) :
    Energy21.paired A n F H = Period21.pairing q n F H :=
  Lemma08.identity A hn hf hh (DefectR36.cross A ho (Space23.seed q false one_pos hf)
    (Space23.seed q true hn hh) (h F hf))

theorem parseval (A : Frame q true) (ho : ∀ o, SpectrumR25.Orthogonal A o)
    (h : AllFirst A.C A.J) {n : ℕ} (hn : 0 < n) : DI21.Parseval A n :=
  ⟨fun _ hf => Lemma07.first A ho hf, fun _ hh => Lemma07.second A ho n hn hh,
   fun _ _ hf hh => identity A ho h hn hf hh⟩

#print axioms obtain_frame
#print axioms upper
#print axioms identity
#print axioms parseval
end FrameR36
end R36
end GoldbachBelowTwo.Hydra051.Independent
