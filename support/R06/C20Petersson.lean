import OnlyValue
import C20Inner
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

namespace C20

/-- The spectral predicate is the full pointwise image of the bundled cusp space. -/
theorem holo_iff (q : ℕ) (k : ℤ) (f : ℍ → ℂ) :
    IsHoloCuspForm q k f ↔ ∃ F : CuspForm (gammaGL q) k, ⇑F = f := Iff.rfl

/-- This predicate includes the condition at every cusp. -/
theorem holo_modular_iff (q : ℕ) (k : ℤ) (f : ModularForm (gammaGL q) k) :
    IsHoloCuspForm q k f ↔ ∀ {c}, IsCusp c (gammaGL q) → c.IsZeroAt f k := by
  rw [← ModularForm.isCuspForm_iff]
  constructor
  · rintro ⟨F,hF⟩
    exact ⟨F, DFunLike.coe_injective hF⟩
  · rintro ⟨F,rfl⟩
    exact ⟨F, rfl⟩

private def window (q : ℕ) : Set ℍ :=
  ⋃ a ∈ repsAt q, (fun w : ℍ ↦ a • w) '' ModularGroup.fd

theorem areaFinite (q : ℕ) : IsFiniteMeasure (areaAt q) := by
  change IsFiniteMeasure (volume.restrict (window q))
  constructor
  rw [Measure.restrict_apply_univ]
  apply measure_biUnion_lt_top (repsAt q).finite_toSet
  intro g _
  have hm : MeasurePreserving (fun z : ℍ ↦ g⁻¹ • z) volume volume :=
    measurePreserving_smul ((g⁻¹ : SL(2,ℤ)) : GL (Fin 2) ℝ) (volume : Measure ℍ)
  have he : (fun w : ℍ ↦ g • w) '' ModularGroup.fd =
      (fun z : ℍ ↦ g⁻¹ • z) ⁻¹' ModularGroup.fd :=
    (Set.preimage_smul_inv g ModularGroup.fd).symm
  rw [he,
    hm.measure_preimage ModularGroup.isClosed_fd.measurableSet.nullMeasurableSet]
  exact Review207.fd_finite

theorem areaOpen {q : ℕ} (hq : 1 ≤ q) :
    ∃ s : Set ℍ, IsOpen s ∧ s.Nonempty ∧ volume.restrict s ≤ areaAt q := by
  obtain ⟨a, _⟩ := (repsAt_ok hq 1).exists
  let g := a.val
  have hn : ModularGroup.fdo.Nonempty := by
    apply Set.Nonempty.of_closure
    rw [← ModularGroup.fd_eq_closure_fdo]
    exact ⟨_, ModularGroup.I_mem_fd⟩
  refine ⟨(fun z : ℍ ↦ g • z) '' ModularGroup.fdo,
    isOpenMap_smul (g : GL (Fin 2) ℝ) _ ModularGroup.isOpen_fdo, hn.image _, ?_⟩
  apply Measure.restrict_mono _ le_rfl
  intro z hz
  exact Set.mem_iUnion₂.mpr ⟨g, a.property, Set.image_mono ModularGroup.fdo_subset_fd hz⟩

/-- At every integral nonnegative weight, including a zero-dimensional space. -/
theorem frameAt {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    ∃ f : Fin (Module.finrank ℂ (CuspForm (gammaGL q) (k : ℤ))) → ℍ → ℂ,
      Audit236.Frame (areaAt q) q k f := by
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let : IsFiniteMeasure (areaAt q) := areaFinite q
  obtain ⟨s,ho,hn,hm⟩ := areaOpen hq
  obtain ⟨b,hb,hg⟩ := orthobasis (gammaGL q) k ho hn hm
  refine ⟨asFun (gammaGL q) k ∘ b, fun i ↦ ⟨b i,rfl⟩, ?_, hg⟩
  rintro u ⟨F,rfl⟩
  exact hb F

/-- An unconditional simultaneous choice for all weights used by the trace. -/
theorem exists_petersson {q : ℕ} (hq : 1 ≤ q) :
    ∃ H : HolData, Petersson (areaAt q) q H := by
  choose f hf using frameAt hq
  exact ⟨⟨fun k ↦ Module.finrank ℂ (CuspForm (gammaGL q) (k : ℤ)), f⟩, fun k ↦ hf k.val⟩

#print axioms holo_iff
#print axioms holo_modular_iff
#print axioms exists_petersson
end C20
end R6
end GoldbachBelowTwo.Hydra051.Independent
