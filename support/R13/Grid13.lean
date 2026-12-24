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
variable {q : ℕ} {I : Type} {U V : I → SL2R}

def sheet (U : I → SL2R) (t : I × GammaAt q) : SL2R := t.2.val * U t.1

structure Grid (q : ℕ) (U V : I → SL2R) : Prop where
  inj : Function.Injective (sheet (q:=q) U)
  invInj : Function.Injective (sheet (q:=q) V)
  pair : ∀ x, (∃ t : I × GammaAt q, sheet U t = x) ↔ ∃ t : I × GammaAt q, sheet V t = x⁻¹

theorem Grid.flip (h : Grid q U V) : Grid q V U := by
  refine ⟨h.invInj,h.inj,fun x => ?_⟩
  simpa only [inv_inv] using (h.pair x⁻¹).symm

theorem Grid.slide (h : Grid q U V) (i : I) {γ : SL2R} (hg : InGamma0 q γ) :
    ∃ t : I × GammaAt q, sheet U t = U i * γ := by
  have one : InGamma0 q 1 := by
    refine ⟨1,fun i j => ?_,by simp⟩
    fin_cases i <;> fin_cases j <;> simp [ent]
  obtain ⟨⟨k,δ⟩,e⟩ := (h.pair (U i)).mp ⟨(i,⟨1,one⟩),one_mul _⟩
  change δ.val * V k = (U i)⁻¹ at e
  apply (h.pair _).mpr
  refine ⟨(k,⟨γ⁻¹ * δ.val,inGamma0_mul (inGamma0_inv hg) δ.property⟩),?_⟩
  change γ⁻¹ * δ.val * V k = _
  rw [mul_assoc,e,mul_inv_rev]

theorem Grid.pull (h : Grid q U V) {x : SL2R}
    (hx : ∃ t : I × GammaAt q, sheet U t = x) {γ : SL2R} (hg : InGamma0 q γ) :
    ∃ t : I × GammaAt q, sheet U t = x * γ := by
  obtain ⟨⟨i,δ⟩,rfl⟩ := hx
  obtain ⟨⟨j,c⟩,e⟩ := h.slide i hg
  change c.val * U j = U i * γ at e
  refine ⟨(j,⟨δ.val * c.val,inGamma0_mul δ.property c.property⟩),?_⟩
  change δ.val * c.val * U j = δ.val * U i * γ
  rw [mul_assoc,e,mul_assoc]

theorem of_cast
    (hu : Function.Injective (fun t : I × InvPair.GroupAt q => InvPair.cast t.2 * U t.1))
    (hv : Function.Injective (fun t : I × InvPair.GroupAt q => InvPair.cast t.2 * V t.1))
    (e : Equiv.Perm (I × InvPair.GroupAt q))
    (he : ∀ t, InvPair.cast (e t).2 * V (e t).1 = (InvPair.cast t.2 * U t.1)⁻¹) :
    Grid q U V := by
  let f : I × InvPair.GroupAt q → I × GammaAt q := fun t =>
    (t.1,⟨InvPair.cast t.2,InvPair.mem_cast t.2⟩)
  have hf : Function.Surjective f := by
    rintro ⟨i,g⟩
    obtain ⟨δ,d⟩ := InvPair.preimage g.property
    exact ⟨(i,δ), Prod.ext rfl (Subtype.ext d)⟩
  have g (A : I → SL2R)
      (ha : Function.Injective (fun t : I × InvPair.GroupAt q => InvPair.cast t.2 * A t.1)) :
      Function.Injective (sheet (q:=q) A) := by
    intro a b
    obtain ⟨x,rfl⟩ := hf a
    obtain ⟨y,rfl⟩ := hf b
    exact fun l => congrArg f (ha l)
  refine ⟨g U hu,g V hv,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨t,rfl⟩ := hf a
    exact ⟨f (e t),he t⟩
  · rintro ⟨a,d⟩
    obtain ⟨t,rfl⟩ := hf a
    obtain ⟨z,rfl⟩ := e.surjective t
    exact ⟨f z,inv_injective ((he z).symm.trans d)⟩

#print axioms Grid.flip
#print axioms Grid.pull
#print axioms of_cast
end Cusp
end R13
end GoldbachBelowTwo.Hydra051.Independent
