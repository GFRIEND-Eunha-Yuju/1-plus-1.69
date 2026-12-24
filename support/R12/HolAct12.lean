import HolBasis12
import I23
import I24
import I25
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

namespace Hol
open H11
variable {q p : ℕ} [NeZero q] {H : HolData}

theorem adjoint (a : B2.AreaHol q H) (k : W) (hp : p.Prime) (i j : Ix H k) :
    holInner (areaAt q) k.val (heckeOp k.val q p (H.form k.val i)) (H.form k.val j) =
    holInner (areaAt q) k.val (H.form k.val i)
      (slashH (fricke q (NeZero.pos q)) k.val (heckeOp k.val q p
         (slashH (fricke q (NeZero.pos q)) k.val (H.form k.val j)))) := by
  have hf := (a k).1 i
  have hg := (a k).1 j
  by_cases d : p ∣ q
  · rw [I24.hecke_fricke_bad_eq_sum (NeZero.pos q) hp d k.property.1,
        I24.hecke_bad_eq_sum hp d]
    exact scaled (NeZero.pos q) hp d hf hg
  have hc := hp.coprime_iff_not_dvd.mpr d
  obtain ⟨s⟩ := Hecke58.sheets (NeZero.pos q) hp hc
  have e := I25.hecke_fricke_good hp d hg
  rw [atW,atW] at e
  rw [e,twice q k.property.1]
  exact s.adjoint hp hc k.val hf hg (I23.gram_integrable a k i i) (I23.gram_integrable a k j j)

theorem coefficients (a : B2.AreaHol q H) : Moves.HolAction q H := by
  apply I15.holAction_of_transform a
  intro p hp k
  let F := H.form k.val
  let σ := fricke q (NeZero.pos q)
  let M : Matrix (Ix H k) (Ix H k) ℂ := Matrix.of fun i j =>
    holInner (areaAt q) k.val (F j) (heckeOp k.val q p (F i))
  refine ⟨M,?_,?_⟩
  · intro i z
    simp only [atI]
    have e := I23.expansion a k (closed hp ((a k).1 i))
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,holInner,M,Matrix.of_apply,F] using
      congrFun e z
  intro j z
  let L := heckeOp k.val q p (slashH σ k.val (F j))
  have e : slashH σ k.val L = ∑ i, (conj (M i j)) • F i := by
    refine (I23.expansion a k (conjugate hp ((a k).1 j))).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have c : conj (M i j) = holInner (areaAt q) k.val (F i) (slashH σ k.val L) :=
      (symm q k.val _ _).trans (adjoint a k hp i j)
    rw [c]
    rfl
  have t := twice q k.property.1 L
  change slashH σ k.val (slashH σ k.val L) = L at t
  rw [e] at t
  change L z = ∑ i, conj (M i j) * slashH σ k.val (F i) z
  rw [← t]
  simp only [slashH,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]

#print axioms adjoint
#print axioms coefficients
end Hol
end R12
end GoldbachBelowTwo.Hydra051.Independent
