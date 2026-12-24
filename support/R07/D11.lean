import One6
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
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace D11

/-- The numerical part of Roelcke II, Satz 8.1, for a positive sequence. -/
theorem escape {e : ℕ → ℝ} (pos : ∀ i, 0 < e i)
    (s : Summable (fun i => (e i ^ 2)⁻¹)) : Tendsto e atTop atTop := by
  refine tendsto_atTop.2 fun L => ?_
  let M := max L 1
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [s.tendsto_atTop_zero.eventually (gt_mem_nhds
    (show (0 : ℝ) < (M ^ 2)⁻¹ from inv_pos.mpr (pow_pos hm _)))] with i hi
  by_contra! h
  have hle : e i ≤ M := h.le.trans (le_max_left _ _)
  apply not_le_of_gt hi
  simpa only [one_div] using (one_div_le_one_div_of_le (pow_pos (pos i) 2)
    (pow_le_pow_left₀ (pos i).le hle 2))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {q : ℕ} {P : Book}

/-- Restrict the classical Hilbert space isometrically to the chosen domain.
The range need not be all of the ambient L². -/
theorem transport (hq : 0 < q)
    (pos : ∀ i, 0 < P.ev i) (four : ∀ i, FourierRow q (P.ev i) (P.form i))
    (R : E →ₗᵢ[ℂ] Lp ℂ 2 (areaAt q)) (v : ℕ → E)
    (orth : ∀ i j, inner ℂ (v i) (v j) = if i = j then 1 else 0)
    (rows : ∀ i, R (v i) =
      (B12.square_integrable hq ((four i).maass hq (pos i))).toLp (P.form i))
    (test : ∀ a : ℝ, 0 < a → ∀ u, ∀ hu : IsMaassCuspForm q (spec a) u,
      ∃ x ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure,
        R x = (B12.square_integrable hq hu).toLp u)
    (s : Summable (fun i => (P.ev i ^ 2)⁻¹)) :
    SeriesRows q P ∧ Tendsto P.ev atTop atTop := by
  refine ⟨⟨pos, four, ?_, ?_⟩, escape pos s⟩
  · intro i j
    have h := R.inner_map_map (v j) (v i)
    rw [rows, rows, inner_area, orth] at h
    simpa only [eq_comm] using h
  · intro hq' a ha u hu
    obtain ⟨x, hx, ex⟩ := test a ha u hu
    rw [← ex]
    let W := Submodule.span ℂ (Set.range (fun i => R (v i)))
    have sub : Submodule.span ℂ (Set.range v) ≤
        W.topologicalClosure.comap R.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact W.le_topologicalClosure (Submodule.subset_span ⟨i,rfl⟩)
    have h : R x ∈ W.topologicalClosure :=
      closure_minimal sub (W.isClosed_topologicalClosure.preimage R.continuous) hx
    simpa only [W, rows] using h

#print axioms escape
#print axioms transport
end D11
end R7
end GoldbachBelowTwo.Hydra051.Independent
