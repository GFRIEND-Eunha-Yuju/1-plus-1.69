import Tile13
import J04
import J07
import Review12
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Cusp
variable {q : ℕ} [NeZero q] {I : Type} [Fintype I] {U V : I → SL2R}
attribute [local instance] Incident.fin
def entry (q : ℕ) (σ τ : SL2R) (U : I → SL2R) (s : ℂ) :=
  ∑ a : Edge q σ τ U, (a.scale : ℂ)^s

theorem analytic (q : ℕ) (σ τ : SL2R) (U : I → SL2R) (s : ℂ) :
    AnalyticAt ℂ (entry q σ τ U) s := by
  unfold entry
  exact (Differentiable.fun_sum (fun a _ => J04.cpow_entire a.pos differentiable_id)).analyticAt _

variable (J : Incident q) (g : Grid q U V) (rat : Rat V)
include g rat

theorem transfer (i : J.ι) (z : ℍ) (s : HalfPlane) :
    (∑ r, J.E i (U r • z) s.val) =
      ∑ j, entry q (J.σ i) (J.σ j) U s.val * J.E j z s.val := by
  let e := Equiv.ofBijective (dest J i g) ⟨inject J i g,onto J i g rat⟩
  exact J07.sum_transfer (K:=J.ι) (X:=fun j => Cosets (J.hs j))
    (B:=fun j => Edge q (J.σ i) (J.σ j) U)
    (F:=fun r => cosetTerm (J.hs i) (U r • z) s) (G:=fun j => cosetTerm (J.hs j) z s)
    (fun _ a => (a.scale : ℂ)^s.val) e
    (fun r => (J.cont i (U r • z)).2 s) (fun j => (J.cont j z).2 s)
    (fun j a x => value J i g j a x z s)

theorem continued :
    ∀ᵐ t : ℝ, ∀ (i : J.ι) (z : ℍ), (∑ r, I14.leftWave J t i (U r • z)) =
      ∑ j, entry q (J.σ i) (J.σ j) U (spectral t) * I14.leftWave J t j z := by
  apply ae_all_iff.mpr
  intro i
  have d := J04.branches_ae J U i 1 (fun j => entry q (J.σ i) (J.σ j) U)
    (J04.meromorphic_of_analytic (fun j => analytic q (J.σ i) (J.σ j) U))
    (fun z s => by rw [one_mul];exact transfer J g rat i z s)
  simpa only [one_mul,I14.leftWave] using d

#print axioms analytic
#print axioms transfer
#print axioms continued
end Cusp
end R13
end GoldbachBelowTwo.Hydra051.Independent
