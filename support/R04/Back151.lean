import Trace151
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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

variable {q : ℕ} [NeZero q]


namespace Article4
open Ordered23

/-- The proposed citation interface does not secretly ask for a stronger
analytic identity than Concrete23. This direction needs no estimates. -/
theorem formula_of_concrete (p : Concrete23) : Formula151 := by
  intro q hq
  obtain ⟨F,K,base,c,d,ei,ew,pe,sp,r⟩ := p q
  refine ⟨F,K,base,ei,ew,pe,?_⟩
  intro l z hs b h n hh hn f hf
  obtain ⟨u,v,hm,_,hk,he⟩ := r b h n hh hn f hf
  refine ⟨u,v,?_,?_,?_⟩
  · rw [← hm.tsum_eq]
    exact maassPrefix_limit hm.summable
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢
      rw [← hk.tsum_eq]
      exact holPrefix_limit (a:=fun k => ∑ i, Fricke64.wk q F K h n f k i) hk.summable
    · exact hk
  · rw [← Geometry17.finite_side q b h n hf,he,unique_mix _ _ hs b hh hn f,
      ← unique_mix _ _ sp b hh hn f,add_right_comm]
    simp only [continuous_eq,SeriesBridge.full,Finset.mul_sum]

theorem formula_iff (u : Topa24) (s : P39.Pascadi39) (g : Audit217.StandardGRH)
    (k : Exceptional17) : Formula151 ↔ Concrete23 :=
  ⟨fun p => concrete u p s g k, formula_of_concrete⟩

#print axioms formula_of_concrete
#print axioms formula_iff
end Article4
end GoldbachBelowTwo.Hydra051.Independent
