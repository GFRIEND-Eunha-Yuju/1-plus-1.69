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

namespace C2

variable {q : ℕ}

local instance areaSFinite (q : ℕ) : SFinite (areaAt q) := by
  unfold areaAt tiles236
  infer_instance

private def sheet (g : ↥(CongruenceSubgroup.Gamma0 q)) : ℍ × ℍ → ℍ × ℍ :=
  Prod.map (fun w : ℍ => g.val • w) id

private lemma act_embedding (g : ↥(CongruenceSubgroup.Gamma0 q)) :
    MeasurableEmbedding (fun w : ℍ => g.val • w) :=
  measurableEmbedding_const_smul (g.val : GL (Fin 2) ℝ)

private lemma sheet_embedding (g : ↥(CongruenceSubgroup.Gamma0 q)) :
    MeasurableEmbedding (sheet g) :=
  (act_embedding g).prodMap MeasurableEmbedding.id

private def sheetMeasure (g : ↥(CongruenceSubgroup.Gamma0 q)) : Measure (ℍ × ℍ) :=
  Measure.map (sheet g) ((areaAt q).prod (areaAt q))

private lemma sum_sheets
    (hcover : Measure.sum (fun g : ↥(CongruenceSubgroup.Gamma0 q) =>
      Measure.map (fun w : ℍ => g.val • w) (areaAt q)) = volume + volume) :
    Measure.sum (sheetMeasure (q := q)) =
      volume.prod (areaAt q) + volume.prod (areaAt q) := by
  rw [← Measure.add_prod, ← hcover, Measure.prod_sum_left]
  apply congrArg Measure.sum
  funext g
  have hm := Measure.map_prod_map (areaAt q) (areaAt q) (act_embedding g).measurable
    (measurable_id : Measurable (id : ℍ → ℍ))
  rw [Measure.map_id] at hm
  exact hm.symm

/-- Unfold the whole-plane variable on the left of the product. Each sheet
is pulled back along the measurable embedding (w,z) ↦ (g • w,z). -/
theorem unfold_double
    (hcover : Measure.sum (fun g : ↥(CongruenceSubgroup.Gamma0 q) =>
      Measure.map (fun w : ℍ => g.val • w) (areaAt q)) = volume + volume)
    (F : ℍ → ℍ → ℂ)
    (hF : Integrable (Function.uncurry F) ((areaAt q).prod volume)) :
    2 * (∫ z, (∫ w, F z w) ∂areaAt q) =
      ∑' g : ↥(CongruenceSubgroup.Gamma0 q),
        ∫ p : ℍ × ℍ, F p.2 (g.val • p.1) ∂(areaAt q).prod (areaAt q) := by
  let H := fun p : ℍ × ℍ => F p.2 p.1
  have hi : Integrable H (volume.prod (areaAt q)) := hF.swap
  have hs : Integrable H (Measure.sum (sheetMeasure (q := q))) := by
    rw [sum_sheets hcover]
    exact hi.add_measure hi
  rw [two_mul, integral_integral_symm hF]
  calc
    _ = ∫ p, H p ∂(volume.prod (areaAt q) + volume.prod (areaAt q)) :=
      (integral_add_measure hi hi).symm
    _ = ∑' g : ↥(CongruenceSubgroup.Gamma0 q), ∫ p, H p ∂sheetMeasure g := by
      rw [← sum_sheets hcover, integral_sum_measure hs]
    _ = _ := tsum_congr fun g => (sheet_embedding g).integral_map H

/-- For a diagonally invariant kernel, reversing the arguments leaves the
integral over the tiled region times the whole upper half-plane unchanged. -/
theorem integral_swap_areaAt (_hq : 0 < q)
    (hcover : Measure.sum (fun g : ↥(CongruenceSubgroup.Gamma0 q) =>
      Measure.map (fun z : ℍ => g.val • z) (areaAt q)) = volume + volume)
    (F : ℍ → ℍ → ℂ)
    (hdiag : ∀ g : ↥(CongruenceSubgroup.Gamma0 q), ∀ z w : ℍ,
      F (g.val • z) (g.val • w) = F z w)
    (hF : Integrable (Function.uncurry F) ((areaAt q).prod volume))
    (hrev : Integrable (Function.uncurry (Function.swap F)) ((areaAt q).prod volume)) :
    (∫ z, (∫ w, F z w) ∂areaAt q) = ∫ z, (∫ w, F w z) ∂areaAt q := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  refine (unfold_double hcover F hF).trans (Eq.trans ?_
    (unfold_double hcover (Function.swap F) hrev).symm)
  let B := fun g : ↥(CongruenceSubgroup.Gamma0 q) =>
    ∫ p : ℍ × ℍ, F (g.val • p.1) p.2 ∂(areaAt q).prod (areaAt q)
  refine Eq.trans ?_ ((Equiv.inv _).tsum_eq B)
  refine tsum_congr fun g => ?_
  calc
    _ = ∫ p : ℍ × ℍ, F ((g⁻¹).val • p.2) p.1 ∂(areaAt q).prod (areaAt q) := by
      apply integral_congr_ae
      filter_upwards with p
      change F p.2 (g.val • p.1) = F ((g.val)⁻¹ • p.2) p.1
      simpa only [smul_inv_smul] using hdiag g ((g.val)⁻¹ • p.2) p.1
    _ = B (g⁻¹) :=
      integral_prod_swap (μ := areaAt q) (ν := areaAt q)
        (fun p : ℍ × ℍ => F ((g⁻¹).val • p.1) p.2)

/-- The integrability of the reversed kernel follows already from that of F.
On each sheet we pull back both the kernel and its norm, then reindex by inversion. -/
theorem integrable_swap_areaAt
    (hcover : Measure.sum (fun g : ↥(CongruenceSubgroup.Gamma0 q) =>
      Measure.map (fun z : ℍ => g.val • z) (areaAt q)) = volume + volume)
    (F : ℍ → ℍ → ℂ)
    (hdiag : ∀ g : ↥(CongruenceSubgroup.Gamma0 q), ∀ z w : ℍ,
      F (g.val • z) (g.val • w) = F z w)
    (hF : Integrable (Function.uncurry F) ((areaAt q).prod volume)) :
    Integrable (Function.uncurry (Function.swap F)) ((areaAt q).prod volume) := by
  have inj : Function.Injective (fun g : SL(2, ℤ) => fun i j : Fin 2 => g i j) := by
    intro a b hab
    ext i j
    exact congrFun (congrFun hab i) j
  let : Countable SL(2, ℤ) := inj.countable
  let H := fun p : ℍ × ℍ => F p.2 p.1
  let G := Function.uncurry F
  have hH : Integrable H (Measure.sum (sheetMeasure (q := q))) := by
    rw [sum_sheets hcover]
    exact hF.swap.add_measure hF.swap
  have flip (g : ↥(CongruenceSubgroup.Gamma0 q)) :
      G ∘ sheet g = (H ∘ sheet (g⁻¹)) ∘ Prod.swap := by
    funext p
    change F (g.val • p.1) p.2 = F p.1 ((g.val)⁻¹ • p.2)
    simpa only [smul_inv_smul] using hdiag g p.1 ((g.val)⁻¹ • p.2)
  have hG : Integrable G (Measure.sum (sheetMeasure (q := q))) := by
    apply integrable_sum_measure
    · intro g
      have h := hH.mono_measure (Measure.le_sum _ (g⁻¹))
      unfold sheetMeasure at h ⊢
      rw [(sheet_embedding g).integrable_map_iff, flip g]
      exact ((sheet_embedding (g⁻¹)).integrable_map_iff.mp h).swap
    · have hn : (fun g : ↥(CongruenceSubgroup.Gamma0 q) =>
          ∫ p, ‖G p‖ ∂sheetMeasure g) =
          (fun g => ∫ p, ‖H p‖ ∂sheetMeasure g) ∘ Equiv.inv _ := by
        funext g
        change (∫ p, ‖G p‖ ∂sheetMeasure g) = ∫ p, ‖H p‖ ∂sheetMeasure (g⁻¹)
        unfold sheetMeasure
        rw [(sheet_embedding g).integral_map, (sheet_embedding (g⁻¹)).integral_map]
        change (∫ p, ‖(G ∘ sheet g) p‖ ∂(areaAt q).prod (areaAt q)) = _
        rw [flip g]
        exact integral_prod_swap (μ := areaAt q) (ν := areaAt q)
          (fun p => ‖(H ∘ sheet (g⁻¹)) p‖)
      rw [hn]
      exact (Equiv.inv _).summable_iff.mpr hH.summable_integral
  rw [sum_sheets hcover] at hG
  exact (integrable_add_measure.mp hG).1.swap

/-- One-sided integrability suffices for exchange. -/
theorem integral_swap_areaAt_of_integrable (hq : 0 < q)
    (hcover : Measure.sum (fun g : ↥(CongruenceSubgroup.Gamma0 q) =>
      Measure.map (fun z : ℍ => g.val • z) (areaAt q)) = volume + volume)
    (F : ℍ → ℍ → ℂ)
    (hdiag : ∀ g : ↥(CongruenceSubgroup.Gamma0 q), ∀ z w : ℍ,
      F (g.val • z) (g.val • w) = F z w)
    (hF : Integrable (Function.uncurry F) ((areaAt q).prod volume)) :
    (∫ z, (∫ w, F z w) ∂areaAt q) = ∫ z, (∫ w, F w z) ∂areaAt q :=
  integral_swap_areaAt hq hcover F hdiag hF (integrable_swap_areaAt hcover F hdiag hF)

end C2
end R6
end GoldbachBelowTwo.Hydra051.Independent
