import FrameR36
import Z36U09
import Z36U10
import Z36U11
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
namespace ColumnR36
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open DefectR36

/-- Scalar L² formula in the paper convention, with constant at index 0. -/
def disc (C : Spatial.CuspBasis q) (X : ℍ → ℂ) (a : ℂ) (i : ℕ) : ℂ :=
  ∫ z, X z * conj (Nat.casesOn (motive := fun _ => ℂ) i a (fun k => C.form k z)) ∂areaAt q

def cont (J : Incident q) (X : ℍ → ℂ) (t : ℝ) (j : J.ι) : ℂ :=
  ∫ z, X z * conj (Regular60.E (ExplicitR33.index J j) z (spectral t)) ∂areaAt q

def total (C : Spatial.CuspBasis q) (J : Incident q) (X : ℍ → ℂ) (a : ℂ) : ℝ :=
  (∑' i, ‖disc C X a i‖^2) +
    1/(4*Real.pi) * (∑ j, ∫ t : ℝ, ‖cont J X t j‖^2)

theorem discrete (C : Spatial.CuspBasis q) (hx : Space23.Good q X) (a : ℂ) :
    (∑' i, ‖disc C X a i‖^2) = ∑' i, ‖d C X i‖^2 := by
  rw [← Lemma09.add_zero _ (FrameR36.upper C hx).1]
  refine tsum_congr fun i => ?_
  cases i with
  | zero =>
    change ‖∫ z, X z * conj a ∂areaAt q‖^2 = ‖(0:ℂ)‖^2
    rw [Lemma09.constant_zero hx]
  | succ k =>
    change ‖∫ z, X z * conj (C.form k z) ∂areaAt q‖^2 = ‖d C X k‖^2
    rw [Lemma11.disc]

theorem match_sum (C : Spatial.CuspBasis q) (hx : Space23.Good q X) (a : ℂ) :
    total C (incident q) X a =
      (∑' i, ‖d C X i‖^2) + 1/(4*Real.pi) * (∫ t : ℝ, ∑ j, ‖e (incident q) X t j‖^2) := by
  unfold total
  rw [discrete C hx a, Lemma10.continuous_eq (r:=cont (incident q) X)
    (FrameR36.upper C hx).2.1 (Lemma11.line (incident q) X)]

theorem equality (C : Spatial.CuspBasis q) (hx : Space23.Good q X) (a : ℂ) :
    Lower C (incident q) X ↔ Parse23.mass q X = total C (incident q) X a := by
  rw [match_sum C hx a]
  exact ⟨fun h => le_antisymm h (FrameR36.upper C hx).2.2,fun h => h.le⟩
#print axioms discrete
#print axioms match_sum
#print axioms equality
end ColumnR36
end R36
end GoldbachBelowTwo.Hydra051.Independent
