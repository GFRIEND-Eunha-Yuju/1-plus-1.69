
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
namespace R28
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
namespace FieldR28
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
abbrev FieldFn := ℝ → ℝ → ℂ
def sq (F : FieldFn) (u : ℝ) : ℝ := ∫ x, ‖F u x‖^2 ∂CollarR26.dx
def sq1 (F V : FieldFn) (u : ℝ) : ℝ := ∫ x, 2 * (V u x * conj (F u x)).re ∂CollarR26.dx
def sq2 (F V A : FieldFn) (u : ℝ) : ℝ :=
  ∫ x, (2 * ‖V u x‖^2 + 2 * (A u x * conj (F u x)).re) ∂CollarR26.dx
def cross (F V : FieldFn) (u : ℝ) := ∫ x, (F u x * conj (V u x)).re ∂CollarR26.dx
def weight (u : ℝ) := Real.exp (2*u)
def Smooth (F : FieldFn) := ContDiff ℝ ∞ (Function.uncurry F)
def D (v : ℝ × ℝ) (F : FieldFn) : FieldFn :=
  fun u x => fderiv ℝ (Function.uncurry F) (u,x) v
abbrev U (F : FieldFn) : FieldFn := D (1,0) F
abbrev X (F : FieldFn) : FieldFn := D (0,1) F
def PDE (F : FieldFn) (k : ℝ) : Prop :=
  ∀ u x, U (U F) u x = -(weight u:ℂ) * X (X F) u x - (k:ℂ) * F u x
def Periodic (F : FieldFn) : Prop := ∀ u x, F u (x+1) = F u x

theorem nonneg (F : FieldFn) (u : ℝ) : 0 ≤ sq F u := integral_nonneg fun _ => sq_nonneg _
theorem slice {F : FieldFn} (h : Continuous (Function.uncurry F)) (u : ℝ) :
    Continuous (F u) := h.comp (show Continuous (fun x : ℝ => (u,x)) by fun_prop)
#print axioms nonneg
#print axioms slice
end FieldR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
