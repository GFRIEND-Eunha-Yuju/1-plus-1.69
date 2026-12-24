import Mathlib

/-! Geometric unfolding and continuity of a shifted integer periodization. -/

noncomputable section

open MeasureTheory Filter TopologicalSpace

namespace GoldbachBelowTwo.Hydra051.Independent
namespace R17
namespace N02

variable {F : ℝ → ℂ}

private def translates (hf : Continuous F) (a : ℝ) (k : ℤ) : C(ℝ, ℂ) :=
  ⟨fun x ↦ F (x + k + a), hf.comp ((continuous_id.add continuous_const).add continuous_const)⟩

/-- Only finitely many translates can meet a fixed compact set. -/
private theorem summable_restrict (hf : Continuous F) (hF : HasCompactSupport F)
    (a : ℝ) (K : Compacts ℝ) :
    Summable (fun k : ℤ ↦ ‖(translates hf a k).restrict K‖) := by
  let S := (fun p : ℝ × ℝ ↦ p.1 - p.2 - a) '' (tsupport F ×ˢ (K : Set ℝ))
  have hS : IsCompact S :=
    (hF.isCompact.prod K.isCompact).image ((continuous_fst.sub continuous_snd).sub continuous_const)
  apply summable_of_hasFiniteSupport
  refine (mem_cofinite.mp (Int.tendsto_coe_cofinite hS.compl_mem_cocompact)).subset ?_
  intro k hk hout
  change (k : ℝ) ∉ S at hout
  apply hk
  apply norm_eq_zero.mpr
  ext1 x
  change F ((x : ℝ) + k + a) = 0
  by_contra hx
  apply hout
  exact ⟨((x : ℝ) + k + a, x), ⟨subset_tsupport F hx, x.property⟩,
    show (x : ℝ) + k + a - x - a = (k : ℝ) by ring⟩

/-- A continuous compactly supported function has a continuous shifted periodization. -/
theorem continuous_periodization (hf : Continuous F) (hF : HasCompactSupport F) (a : ℝ) :
    Continuous (fun x : ℝ ↦ ∑' k : ℤ, F (x + k + a)) := by
  have hs := ContinuousMap.summable_of_locally_summable_norm (summable_restrict hf hF a)
  have he : (fun x : ℝ ↦ ∑' k : ℤ, F (x + k + a)) = ⇑(∑' k : ℤ, translates hf a k) :=
    funext (ContinuousMap.tsum_apply hs)
  rw [he]
  exact (∑' k : ℤ, translates hf a k).continuous

/-- Integrating the shifted periodization over one period unfolds to the full integral. -/
theorem unfold_int (hf : Continuous F) (hF : HasCompactSupport F) (a : ℝ) :
    (∫ x in (0 : ℝ)..1, ∑' k : ℤ, F (x + k + a)) = ∫ x : ℝ, F x := by
  have hi : Integrable F := hf.integrable_of_hasCompactSupport hF
  calc
    _ = ∑' k : ℤ, ∫ x in (0 : ℝ)..1, translates hf a k x :=
      (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
        (f := translates hf a) (a := 0) (b := 1) (summable_restrict hf hF a _)).symm
    _ = ∫ x : ℝ, F (x + a) := (hi.comp_add_right a).hasSum_intervalIntegral_comp_add_int.tsum_eq
    _ = ∫ x : ℝ, F x := integral_add_right_eq_self F a

#print axioms unfold_int
#print axioms continuous_periodization

end N02
end R17
end GoldbachBelowTwo.Hydra051.Independent
