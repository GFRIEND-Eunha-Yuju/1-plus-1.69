import Parse23
import U13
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
namespace R23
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
namespace Apply23
open Columns23 R18.ClassicalTrace Cell24 Parse23
attribute [local instance] Incident.fin
variable {q n : ℕ} [NeZero q] {F H : ℝ → ℂ}

theorem identity (A : Frame q true) (h : Isometry A.C A.J)
    (hn : 0 < n) (hf : FoldPairs.test F) (hh : FoldPairs.test H) :
    Energy21.paired A n F H = Period21.pairing q n F H := by
  have eq := Parse23.cross A h (Space23.seed q false one_pos hf) (Space23.seed q true hn hh)
  have et := Part13.pairing_congr (incoming A hf) (outgoing A hn hh)
  rw [et] at eq
  simp_rw [Columns23.first A hf, Columns23.second A hn hh,Complex.conj_conj] at eq
  exact eq

theorem parseval (A : Frame q true) (h : Isometry A.C A.J) (hn : 0 < n) :
    DI21.Parseval A n := by
  refine ⟨fun F hf => ?_,fun H hh => ?_,fun F H hf hh => identity A h hn hf hh⟩
  · exact Part13.transport (Columns23.first A hf) (incoming A hf)
      (Parse23.energy h (Space23.seed q false one_pos hf))
  · exact Part13.transport (Columns23.second A hn hh) (outgoing A hn hh)
      (Parse23.energy h (Space23.seed q true hn hh))

def Plancherel : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ C : Spatial.CuspBasis q, ∃ J : Incident q, Isometry C J

theorem level (h : Plancherel) (q : ℕ) [NeZero q] :
    ∃ A : Frame q true, ∀ n : ℕ, 0 < n → DI21.Parseval A n := by
  obtain ⟨C,J,hC⟩ := h q
  let L := C.rows.level
  obtain ⟨A,eC,_,eJ⟩ := R18.ClassicalTrace.realize C L.H L.area J true
  refine ⟨A,fun _ hn => parseval A ?_ hn⟩
  rwa [eC,eJ]

theorem spectral (h : Plancherel) : DI21.Spectral := by
  intro q _ n hn
  obtain ⟨A,a⟩ := level h q
  exact ⟨A,a n hn⟩

theorem minus (h : Plancherel) : Frames21.Row true :=
  Orbits22.minus (spectral h)

theorem concrete (s : Mixed18.SieveInfty) (h : Plancherel) (p : Frames21.Plus) :
    Concrete23 := Finish22.concrete s (spectral h) p
#print axioms identity
#print axioms parseval
#print axioms level
#print axioms spectral
#print axioms minus
#print axioms concrete
end Apply23
end R23
end GoldbachBelowTwo.Hydra051.Independent
