import FieldR28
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
namespace PartialR28
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open FieldR28
variable {F : FieldFn}
theorem smoothD (h : FieldR28.Smooth F) (v : ℝ × ℝ) : FieldR28.Smooth (FieldR28.D v F) := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry F)) := ContDiff.fderiv_right h (by simp)
  exact hf.clm_apply (contDiff_const (c:=v))
theorem du (h : FieldR28.Smooth F) (u x : ℝ) : HasDerivAt (fun y => F y x) (FieldR28.U F u x) u := by
  have H : HasDerivAt (fun y : ℝ => (y,x)) (1,0) u :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact ((ContDiff.differentiable h (by simp)) (u,x)).hasFDerivAt.comp_hasDerivAt u H
theorem dhor (h : FieldR28.Smooth F) (u x : ℝ) : HasDerivAt (F u) (X F u x) x := by
  have H : HasDerivAt (fun y : ℝ => (u,y)) (0,1) x :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact ((ContDiff.differentiable h (by simp)) (u,x)).hasFDerivAt.comp_hasDerivAt x H
theorem second (h : FieldR28.Smooth F) (v w : ℝ × ℝ) (u x : ℝ) :
    FieldR28.D v (FieldR28.D w F) u x =
    fderiv ℝ (fderiv ℝ (Function.uncurry F)) (u,x) v w := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry F)) := ContDiff.fderiv_right h (by simp)
  have dh := ((hf.differentiable (by simp)) (u,x)).hasFDerivAt.clm_apply
    (hasFDerivAt_const w (u,x) (𝕜:=ℝ))
  change fderiv ℝ (fun z => fderiv ℝ (Function.uncurry F) z w) (u,x) v = _
  rw [dh.fderiv]
  simp
theorem commute (h : FieldR28.Smooth F) : FieldR28.U (X F) = X (FieldR28.U F) := by
  funext u x
  rw [show FieldR28.U (X F) u x = _ from second h (1,0) (0,1) u x,
      show X (FieldR28.U F) u x = _ from second h (0,1) (1,0) u x]
  exact (ContDiff.contDiffAt h (x:=(u,x))).isSymmSndFDerivAt (by simp) _ _
theorem twice (h : FieldR28.Smooth F) : FieldR28.U (X (X F)) = X (X (FieldR28.U F)) := by
  rw [commute (F := X F) (smoothD h (0,1)),commute h]
#print axioms smoothD
#print axioms du
#print axioms dhor
#print axioms commute
#print axioms twice
end PartialR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
