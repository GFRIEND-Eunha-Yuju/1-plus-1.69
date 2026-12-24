import OnlyValue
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
namespace R6

namespace C7

/-- Each full-group element is uniquely a subgroup element times a representative.
The order is forced by the membership test in `Reps`. -/
def repsEquiv {q : ℕ} {R : Finset SL(2,ℤ)} (hr : Reps q R) :
    (↥(CongruenceSubgroup.Gamma0 q) × ↥R) ≃ SL(2,ℤ) :=
  Equiv.ofBijective (fun p ↦ p.1.val * p.2.val) (by
    constructor
    · rintro ⟨a, r⟩ ⟨b, t⟩ he
      change a.val * r.val = b.val * t.val at he
      have hrt : r = t := (hr (a.val * r.val)).unique
        (by rw [mul_inv_cancel_right]; exact a.property)
        (by rw [he, mul_inv_cancel_right]; exact b.property)
      subst t
      have hab : a = b := Subtype.ext (mul_right_cancel he)
      subst b
      rfl
    · intro g
      obtain ⟨r, h, _⟩ := hr g
      exact ⟨(⟨g * r.val⁻¹, h⟩, r), inv_mul_cancel_right g r.val⟩)

/-- Reindex any family of measures, with no finiteness assumption on their mass. -/
theorem reindex {q : ℕ} {R : Finset SL(2,ℤ)} (hr : Reps q R)
    {X : Type*} [MeasurableSpace X] (μ : SL(2,ℤ) → Measure X) :
    (Measure.sum fun a : ↥(CongruenceSubgroup.Gamma0 q) ↦
      Measure.sum fun r : ↥R ↦ μ (a.val * r.val)) = Measure.sum μ := by
  refine (Measure.sum_sum (fun (a : ↥(CongruenceSubgroup.Gamma0 q)) (r : ↥R) ↦
    μ (a.val * r.val))).trans ?_
  exact Measure.sum_comp_equiv (repsEquiv hr) μ

private lemma preserve (g : SL(2,ℤ)) :
    MeasurePreserving (fun z : ℍ ↦ g • z) volume volume :=
  measurePreserving_smul (g : GL (Fin 2) ℝ) (volume : Measure ℍ)

/-- The area on one translated tile is the pushforward of the restricted measure. -/
theorem map_fd (r : SL(2,ℤ)) :
    Measure.map (fun z : ℍ ↦ r • z) (volume.restrict ModularGroup.fd) =
      volume.restrict ((fun z : ℍ ↦ r • z) '' ModularGroup.fd) := by
  have e : MeasurableEmbedding (fun z : ℍ ↦ r • z) :=
    measurableEmbedding_const_smul (r : GL (Fin 2) ℝ)
  exact ((preserve r).restrict_image_emb e ModularGroup.fd).map_eq

/-- Transfer the orbit sum itself, before using any full-group tiling formula. -/
theorem gamma0_sum_eq_full {q : ℕ} (hq : 0 < q) :
    (Measure.sum fun a : ↥(CongruenceSubgroup.Gamma0 q) ↦
      Measure.map (fun z : ℍ ↦ a.val • z) (areaAt q)) =
    (Measure.sum fun g : SL(2,ℤ) ↦
      Measure.map (fun z : ℍ ↦ g • z) (volume.restrict ModularGroup.fd)) := by
  refine Eq.trans ?_ (reindex (repsAt_ok hq) (fun g ↦
    Measure.map (fun z : ℍ ↦ g • z) (volume.restrict ModularGroup.fd)))
  apply congrArg Measure.sum
  funext a
  rw [PairArea58.area_sum hq, ← Measure.sum_coe_finset,
    Measure.map_sum (preserve a.val).measurable.aemeasurable]
  apply congrArg Measure.sum
  funext r
  rw [← map_fd r.val, Measure.map_map (preserve a.val).measurable
    (preserve r.val).measurable]
  simp only [Function.comp_def, mul_smul]

/-- The full-group multiplicity passes unchanged to the actual level-`q` area. -/
theorem gamma0_tiling {q : ℕ} (hq : 0 < q)
    (hfull : (Measure.sum fun g : SL(2,ℤ) ↦
      Measure.map (fun z : ℍ ↦ g • z) (volume.restrict ModularGroup.fd)) = volume + volume) :
    (Measure.sum fun g : ↥(CongruenceSubgroup.Gamma0 q) ↦
      Measure.map (fun z : ℍ ↦ g.val • z) (areaAt q)) = volume + volume :=
  (gamma0_sum_eq_full hq).trans hfull

#print axioms repsEquiv
#print axioms reindex
#print axioms map_fd
#print axioms gamma0_sum_eq_full
#print axioms gamma0_tiling

end C7
end R6
end GoldbachBelowTwo.Hydra051.Independent
