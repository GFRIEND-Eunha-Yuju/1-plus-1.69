import MixedR38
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
namespace R38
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
namespace CancelR38
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open LimitR38 R21.Period21 UnitSignR27
def Null (C : Spatial.CuspBasis q) (n : ℕ) : Prop :=
  ∀ F (hf : FoldPairs.test F) H, FoldPairs.test H →
    (∫ z, (Period21.series q 1 false F z -
      output C (Space23.seed q false one_pos hf) z) * conj (Period21.series q n true H z)
      ∂areaAt q) = 0

def Law : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n → ∃ C : Spatial.CuspBasis q, Null C n

theorem pair {n : ℕ} (hn : 0 < n) (h : Null A.C n) (j : A.J = incident q)
    (hf : FoldPairs.test F) (hh : FoldPairs.test H) :
    Energy21.paired A n F H = Period21.pairing q n F H := by
  apply R36.Lemma08.identity A hn hf hh
  have r := MixedR38.residual A.C (Space23.seed q false one_pos hf)
    (Space23.seed q true hn hh) (Small24.seed q true hn hh).2
  rw [j]
  exact (sub_eq_zero.mp (r.trans (h F hf H hh))).symm

theorem spectral (h : Law) : DI21.Spectral := by
  intro q _ n hn
  obtain ⟨C,hC⟩ := h q n hn
  obtain ⟨A,e,j,ho⟩ := FrameR36.obtain_frame C
  rw [← e] at hC
  exact ⟨A,fun _ hf => R36.Lemma07.first A ho hf,fun _ hh => R36.Lemma07.second A ho n hn hh,
    fun _ _ hf hh => pair hn hC j hf hh⟩

theorem minus (d : Law) : Frames21.Row true := Orbits22.minus (spectral d)
theorem both (s : Mixed18.SieveInfty) (d : Law) (p : OneSign false) : R17.Printed.Mixed := by
  have r := of_row s (minus d)
  intro q _ b
  cases b
  · exact p q
  · exact r q

theorem concrete (s : Mixed18.SieveInfty) (d : Law) (p : OneSign false) : Concrete23 :=
  ((Anchor.iff_trace (Journals.sieve_iff.mp (Mixed18.sieve s))).mp (both s d p)).2

theorem data (s : Mixed18.SieveInfty) (d : Law) (p : OneSign false) (w : R17.Printed.Same) :
    T17Data ∧ F07Data := by
  have di := Journals.sieve_iff.mp (Mixed18.sieve s)
  exact R17.Cited.data ⟨s.choose,di s.choose⟩ (both s d p) w
#print axioms pair
#print axioms spectral
#print axioms minus
#print axioms both
#print axioms concrete
#print axioms data
end CancelR38
end R38
end GoldbachBelowTwo.Hydra051.Independent
