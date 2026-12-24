import C20Petersson
import ExactHecke58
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

/-- All good indices simultaneously, on a potentially different basis. -/
theorem exists_petersson_eigen {q : ℕ} (hq : 1 ≤ q) :
    ∃ K : HolData, Petersson (areaAt q) q K ∧ EigenH q K := by
  obtain ⟨K,hK⟩ := exists_petersson hq
  exact hK.diagonalize (HolLaw58.laws_of_sheets hq hK
    (fun _ hp hc ↦ Hecke58.sheets hq hp hc))

/-- The prime double-coset interface without the fixed spectral table. -/
theorem goalH : HolLaw58.GoalH :=
  HolLaw58.fhol_of_sheets (fun _ hq ↦ exists_petersson hq)
    (fun _ hq _ hp hc ↦ Hecke58.sheets hq hp hc)

section
variable {q k d : ℕ} {μ : Measure ℍ} [IsFiniteMeasure μ] [NeZero q]
  {s : Set ℍ} (ho : IsOpen s) (hn : s.Nonempty) (hm : volume.restrict s ≤ μ)

local notation "E" => CuspForm (gammaGL q) (k : ℤ)

/-- Both directions, for an arbitrary listed family. Equalities are pointwise. -/
theorem frame_iff_onb (f : Fin d → ℍ → ℂ) :
    letI : InnerProductSpace.Core ℂ E := peterssonCore (gammaGL q) k ho hn hm
    letI : NormedAddCommGroup E :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    letI : InnerProductSpace ℂ E := InnerProductSpace.ofCore inferInstance
    Audit236.Frame μ q k f ↔
      ∃ B : OrthonormalBasis (Fin d) ℂ E, asFun (gammaGL q) k ∘ B = f := by
  let : InnerProductSpace.Core ℂ E := peterssonCore (gammaGL q) k ho hn hm
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ E := InnerProductSpace.ofCore inferInstance
  let A := asFun (gammaGL q) k
  constructor
  · intro h
    have hc (i : Fin d) : ∃ F : E, A F = f i := h.cusp i
    choose b hb using hc
    have he : A ∘ b = f := funext hb
    have hon : Orthonormal ℂ b := by
      apply orthonormal_iff_ite.mpr
      intro i j
      have hij := h.gram i j
      rw [← hb i, ← hb j] at hij
      exact hij
    have hs : ⊤ ≤ Submodule.span ℂ (Set.range b) := by
      intro F _
      have hv := h.span (A F) ⟨F,rfl⟩
      rw [← he, Set.range_comp, ← Submodule.map_span] at hv
      obtain ⟨G,hG,hGF⟩ := hv
      have heq : G = F := DFunLike.coe_injective hGF
      exact heq ▸ hG
    exact ⟨OrthonormalBasis.mk hon hs, by rw [OrthonormalBasis.coe_mk]; exact he⟩
  · rintro ⟨B,rfl⟩
    refine ⟨fun i ↦ ⟨B i,rfl⟩, ?_, fun i j ↦ B.inner_eq_ite i j⟩
    rintro u ⟨F,rfl⟩
    rw [Set.range_comp, ← Submodule.map_span]
    refine ⟨F, ?_, rfl⟩
    rw [← B.coe_toBasis, B.toBasis.span_eq]
    exact Submodule.mem_top

end

theorem dim_eq {q : ℕ} (hq : 1 ≤ q) {H : HolData} (hH : Petersson (areaAt q) q H)
    (k : Weights false) :
    H.dim k.val = Module.finrank ℂ (CuspForm (gammaGL q) (k.val : ℤ)) := by
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let : IsFiniteMeasure (areaAt q) := areaFinite q
  obtain ⟨s,ho,hn,hm⟩ := areaOpen hq
  let : InnerProductSpace.Core ℂ (CuspForm (gammaGL q) (k.val : ℤ)) :=
    peterssonCore (gammaGL q) k.val ho hn hm
  let : NormedAddCommGroup (CuspForm (gammaGL q) (k.val : ℤ)) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ (CuspForm (gammaGL q) (k.val : ℤ)) :=
    InnerProductSpace.ofCore inferInstance
  obtain ⟨B,_⟩ := (frame_iff_onb (q := q) (k := k.val) ho hn hm _).mp (hH k)
  exact (Fintype.card_fin _).symm.trans (Module.finrank_eq_card_basis B.toBasis).symm

#print axioms frame_iff_onb
#print axioms dim_eq
#print axioms exists_petersson_eigen
#print axioms goalH
end C20
end R6
end GoldbachBelowTwo.Hydra051.Independent
