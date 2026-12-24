import ProjectR37
import Z37U01
import Z37U10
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
namespace R37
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
namespace TransferR37
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open ProjectR37
variable {α : Type} {φ : α → ℍ → ℂ}
def raw (q : ℕ) (X : ℍ → ℂ) (φ : α → ℍ → ℂ) (i : α) :=
  ‖∫ z, X z * conj (φ i z) ∂areaAt q‖ ^ 2

theorem finite_le (C : Spatial.CuspBasis q) (hx : Space23.Good q X)
    (ho : Ortho q φ) (s : Finset α) :
    ∑ i ∈ s, raw q X φ i ≤ ∑' i, ‖d C X i‖ ^ 2 := by
  have hy := Lemma01.smooth_sum s φ
    (fun i => conj (ProjectR37.pairing q X (φ i))) ho.smooth
  have h := ProjectR37.compare C hx.two (FrameR36.upper C hx).1 hy
  rw [ProjectR37.external ho hx.two] at h
  refine le_trans (b := ∑ i ∈ s, ‖ProjectR37.pairing q X (φ i)‖^2) ?_
    (by linarith only [h])
  exact le_of_eq (Finset.sum_congr rfl fun i _ =>
    congrArg (fun x : ℝ => x^2) (Lemma05.flip (q:=q) X (φ i)))

theorem transfer (C : Spatial.CuspBasis q) (hx : Space23.Good q X)
    (ho : Ortho q φ) :
    Summable (raw q X φ) ∧ (∑' i, raw q X φ i) ≤ ∑' i, ‖d C X i‖^2 :=
  Lemma10.bound _ _ (fun _ => sq_nonneg _) (finite_le C hx ho)

theorem bound (C D : Spatial.CuspBasis q) (hx : Space23.Good q X) :
    (∑' i, ‖d C X i‖ ^ 2) ≤ ∑' i, ‖d D X i‖ ^ 2 := by
  have h : Ortho q C.form := ⟨Lemma02.basis C,fun i j => by rw [C.gram]; split <;> simp_all⟩
  refine le_trans (b := ∑' i, raw q X C.form i) ?_ (transfer D hx h).2
  exact le_of_eq (tsum_congr fun i =>
    congrArg (fun x : ℝ => x^2) (R36.Lemma11.disc C X i).symm)

theorem independent (C D : Spatial.CuspBasis q) (hx : Space23.Good q X) :
    (∑' i, ‖d C X i‖ ^ 2) = ∑' i, ‖d D X i‖ ^ 2 :=
  le_antisymm (bound C D hx) (bound D C hx)

#print axioms finite_le
#print axioms transfer
#print axioms independent
end TransferR37
end R37
end GoldbachBelowTwo.Hydra051.Independent
