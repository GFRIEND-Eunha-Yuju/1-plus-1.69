import FieldR28
import InteriorR28
import Z28U06
import Z28U07
import Z28U08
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
namespace DynamicsR28
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open FieldR28
variable {F V W : FieldFn}
theorem first (f : Continuous (Function.uncurry F)) (v : Continuous (Function.uncurry V))
    (h : ∀ u x, HasDerivAt (fun y => F y x) (V u x) u) (u : ℝ) :
    HasDerivAt (FieldR28.sq F) (sq1 F V u) u :=
  Lemma07.energy_der f v h u
theorem second (f : Continuous (Function.uncurry F)) (v : Continuous (Function.uncurry V))
    (w : Continuous (Function.uncurry W))
    (h : ∀ u x, HasDerivAt (fun y => F y x) (V u x) u)
    (h' : ∀ u x, HasDerivAt (fun y => V y x) (W u x) u) (u : ℝ) :
    HasDerivAt (sq1 F V) (sq2 F V W u) u :=
  Lemma08.energy_second F V W f v w h h' Lemma06.mean_der u

theorem estimate (f : Continuous (Function.uncurry F)) (v : Continuous (Function.uncurry V))
    (w : Continuous (Function.uncurry W)) {Z : FieldFn} (z : Continuous (Function.uncurry Z))
    (h : ∀ u x, HasDerivAt (fun y => F y x) (V u x) u)
    (h' : ∀ u x, HasDerivAt (fun y => V y x) (W u x) u)
    (h'' : ∀ u x, HasDerivAt (fun y => W y x) (Z u x) u)
    (k : ℝ)
    (e : ∀ y, 2 * FieldR28.sq V y - 2 * |k| * FieldR28.sq F y ≤ sq2 F V W y)
    (l : ∀ y, -(2*|k| * (1+|k|))*FieldR28.sq F y ≤ sq2 V W Z y + (1+|k|)*sq2 F V W y)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ y, 0 < y → FieldR28.sq F y ≤ B * Real.exp (-y)) (u : ℝ) (hu : 2 < u) :
    FieldR28.sq V u ≤ InteriorR28.factor |k| * (B * Real.exp (-(u-2))) := by
  apply InteriorR28.local_bound (abs_nonneg _) (by positivity) (first f v h) (second f v w h h')
    (first v w h') (second v w z h' h'') e l
  intro y hy
  exact ⟨nonneg F _, (hb y (by linarith [hy.1])).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hy.1)) hB)⟩
#print axioms first
#print axioms second
#print axioms estimate
end DynamicsR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
