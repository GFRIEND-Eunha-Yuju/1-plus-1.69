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

namespace I04

variable {q p : ℕ} {f : ℍ → ℂ}

/-- Right translation by Γ₀(q) permutes the good-prime summands up to left
translation by Γ₀(q). Pointwise invariance suffices for the unnormalized sum. -/
theorem doubleCoset_invar (hp : p.Prime) (hc : p.Coprime q) (hf : R6.Invar q f) :
    R6.Invar q (Forum40.doubleCoset 0 p f) := by
  obtain ⟨s⟩ := MaaAux57.branches hp hc
  intro γ hγ z
  obtain ⟨e, he⟩ := s.perm γ hγ
  rw [s.pack, s.pack]
  refine Eq.trans ?_ (Equiv.sum_comp e (fun i ↦ f (s.M i z)))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨δ, hδ, hi⟩ := he i
  exact (congrArg f (hi z)).trans (hf δ hδ _)

/-- At a prime away from the level, the weight-zero Hecke operator preserves
Γ₀(q)-invariance of arbitrary functions on the upper half-plane. -/
theorem heckeOp_invar (hp : p.Prime) (hd : ¬ p ∣ q) (hf : R6.Invar q f) :
    R6.Invar q (heckeOp 0 q p f) := by
  have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr hd
  rw [Forum40.normalized hp hc]
  intro γ hγ z
  simp only [Pi.smul_apply, doubleCoset_invar hp hc hf γ hγ z]

#print axioms doubleCoset_invar
#print axioms heckeOp_invar

end I04
end R12
end GoldbachBelowTwo.Hydra051.Independent
