import Good12
import I01
import I03
import I04
import I07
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
variable {q p : ℕ} {κ : ℂ} {f : ℍ → ℂ}
theorem maass (hp : p.Prime) (hf : IsMaassCuspForm q κ f) :
    IsMaassCuspForm q κ (Pull.branch q p hp.pos f) := by
  by_cases d : p ∣ q
  · exact I07.branch_maass hp d hf (I03.branch_invar_bad hp.pos d hf.invariant)
  · rw [show Pull.branch q p hp.pos f = heckeOp 0 q p f from
      funext (I01.branch_eq_heckeOp hp f)]
    exact Good.preserves hp (hp.coprime_iff_not_dvd.mpr d) hf

theorem invariant (hp : p.Prime) (hf : R6.Invar q f) : R6.Invar q (Pull.branch q p hp.pos f) := by
  by_cases d : p ∣ q
  · exact I03.branch_invar_bad hp.pos d hf
  · rw [show Pull.branch q p hp.pos f = heckeOp 0 q p f from
      funext (I01.branch_eq_heckeOp hp f)]
    exact I04.heckeOp_invar hp d hf

#print axioms maass
#print axioms invariant
end Action
end R12
end GoldbachBelowTwo.Hydra051.Independent
