import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Resolution
open Module
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (E : ℝ → Submodule ℂ V) [∀ a, FiniteDimensional ℂ (E a)]
abbrev Idx := Σ a : ℝ, Fin (finrank ℂ (E a))
def elem (i : Idx E) : V := (stdOrthonormalBasis ℂ (E i.1) i.2 : E i.1)

theorem orth
    (orthog : ∀ a b, a ≠ b → ∀ x ∈ E a, ∀ y ∈ E b, inner ℂ x y = 0) :
    Orthonormal ℂ (elem E) := by
  rw [orthonormal_iff_ite]
  rintro ⟨a,i⟩ ⟨b,j⟩
  by_cases ab : a = b
  · subst b
    have eq := orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ (E a)).orthonormal i j
    simpa [elem,Submodule.coe_inner] using eq
  · have h : (⟨a,i⟩ : Idx E) ≠ ⟨b,j⟩ := fun e => ab (congrArg Sigma.fst e)
    rw [ite_eq_right h]
    exact orthog a b ab _ (stdOrthonormalBasis ℂ (E a) i).property _
      (stdOrthonormalBasis ℂ (E b) j).property

theorem spans : Submodule.span ℂ (Set.range (elem E)) = ⨆ a, E a := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨a,i⟩,rfl⟩
    exact (le_iSup E a) (stdOrthonormalBasis ℂ (E a) i).property
  · refine iSup_le fun a => ?_
    let S := Submodule.span ℂ (Set.range (elem E))
    have h : ⊤ ≤ S.comap (E a).subtype := by
      rw [← (stdOrthonormalBasis ℂ (E a)).toBasis.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span (s:=Set.range (elem E)) ⟨⟨a,i⟩,rfl⟩
    exact fun x hx => h (show (⟨x,hx⟩ : E a) ∈ ⊤ from trivial)
#print axioms orth
#print axioms spans
end Resolution
end R10
end GoldbachBelowTwo.Hydra051.Independent
