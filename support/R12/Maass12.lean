import Block12
import I10
import I11
import Forum11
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
namespace R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Action
variable {q : ℕ} [NeZero q]

theorem adjoint (p : ℕ) (hp : p.Prime) : PairLaw q p hp.pos := by
  by_cases d : p ∣ q
  · exact pair_bad hp d
  exact pair_good hp d (fun g hg z => I10.hecke_fricke_good_apply (NeZero.pos q) hp d hg z)

theorem operator (C : Spatial.CuspBasis q) : Pull.Operator C :=
  block C (fun _ h => I11.eigen_of_maass h) adjoint

theorem coefficients (C : Spatial.CuspBasis q) (b : Bool) : Moves.MaaAction C b :=
  Pull.matrix C (operator C) b

theorem maass_recursion (u : Topa24) (s : Sieve) (C : Spatial.CuspBasis q)
    (b : Bool) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    PrimeStep.Recurs q (fun x y => Kuz.Fiber.maass C b x y (Kuz.transform b f)) :=
  Moves.maa u s (coefficients C b) hf

#print axioms adjoint
#print axioms operator
#print axioms coefficients
#print axioms maass_recursion
#check @operator
#check @coefficients
end Action
end R12
end GoldbachBelowTwo.Hydra051.Independent
