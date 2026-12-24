import MixR36
import Z36U14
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
namespace DiagR36
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open MixR36 FrameR36
theorem test (C : Spatial.CuspBasis q) (h : Single C) (hf : FoldPairs.test F) :
    MixR36.At C F := by
  obtain ⟨a,b,r,s,ha,wa,hb,wb,hr,wr,hs,ws,e⟩ := Lemma14.split hf
  rw [e]
  exact MixR36.combine C (Lemma13.test_mix ha hb _) (Lemma13.test_mix hr hs _)
    (MixR36.combine C ha hb (white C h ha wa) (white C h hb wb) _)
    (MixR36.combine C hr hs (white C h hr wr) (white C h hs ws) _) _

theorem all (C : Spatial.CuspBasis q) (h : Single C) :
    AllFirst C (incident q) := fun _ hf => test C h hf

theorem level (C : Spatial.CuspBasis q) (h : Single C) :
    ∃ A : Frame q true, A.C = C ∧ A.J = incident q ∧ ∀ n : ℕ, 0 < n → DI21.Parseval A n := by
  obtain ⟨A,hC,hJ,ho⟩ := obtain_frame C
  refine ⟨A,hC,hJ,fun n hn => FrameR36.parseval A ho ?_ hn⟩
  rw [hC,hJ]
  exact all C h

def Law : Prop := ∀ (q : ℕ) [NeZero q], ∃ C : Spatial.CuspBasis q, Single C

theorem spectral (h : Law) : DI21.Spectral := by
  intro q _ n hn
  obtain ⟨C,hC⟩ := h q
  obtain ⟨A,_,_,hp⟩ := level C hC
  exact ⟨A,hp n hn⟩

theorem minus (h : Law) : Frames21.Row true := Orbits22.minus (spectral h)

#print axioms test
#print axioms all
#print axioms level
#print axioms spectral
#print axioms minus
end DiagR36
end R36
end GoldbachBelowTwo.Hydra051.Independent
