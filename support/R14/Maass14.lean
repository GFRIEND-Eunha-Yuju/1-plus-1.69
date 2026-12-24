import Block14
import K13
import K17
import K18
import Kernels14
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
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace SameM
open R11.Moves
variable {q : ℕ} [NeZero q]

theorem maass (C : Spatial.CuspBasis q) (s : R7.Published.Sieve) (b : Bool)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    K13.Good q (fun h n => TwoCusps.discrete C false b h n f) := by
  intro p h n hp hh hn d
  have e := four_eq_of_adjoint C (fun b h n {_} hg => K18.summable C Proven.topa s b h n hg)
    b (p * ·) (R11.Moves.down q p) (K17.op C b p hp d) h n hf
  rw [← Moves.eval_down (q:=q) p h (fun x => TwoCusps.discrete C false b x n f) (by simp [TwoCusps.discrete]),
      ← Moves.eval_down (q:=q) p n (fun x => TwoCusps.discrete C false b h x f) (by simp [TwoCusps.discrete])]
  exact e

#print axioms maass
end SameM
end R14
end GoldbachBelowTwo.Hydra051.Independent
