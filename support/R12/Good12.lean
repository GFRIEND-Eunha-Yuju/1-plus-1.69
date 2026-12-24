import MaaLaw58
import Correspondence58
import Pack58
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

namespace Good
variable {q p : ℕ} {κ τ : ℂ} {f g : ℍ → ℂ}
theorem preserves (hp : p.Prime) (hc : p.Coprime q) (hf : IsMaassCuspForm q κ f) :
    IsMaassCuspForm q κ (heckeOp 0 q p f) := by
  obtain ⟨s⟩ := MaaAux57.branches hp hc
  exact s.closed hp hc hf

theorem self (hq : 1 ≤ q) (hp : p.Prime) (hc : p.Coprime q)
    (hf : IsMaassCuspForm q κ f) (hg : IsMaassCuspForm q τ g) :
    (∫ z, heckeOp 0 q p f z * conj (g z) ∂areaAt q) =
      ∫ z, f z * conj (heckeOp 0 q p g z) ∂areaAt q := by
  have h := MaaLaw58.adjoint hq hp hc (Hecke57.center_smul hp)
    (Hecke57.pack_zero hp) (Hecke57.actual hq hp hc) hf hg
  rwa [PairArea58.pair hq (nice (preserves hp hc hf)) (nice hg),
    PairArea58.pair hq (nice hf) (nice (preserves hp hc hg))] at h

#print axioms preserves
#print axioms self
end Good
end R12
end GoldbachBelowTwo.Hydra051.Independent
