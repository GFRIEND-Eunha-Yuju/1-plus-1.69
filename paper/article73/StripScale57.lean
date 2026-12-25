import StripVolume57
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
/-! Moving heights for the right cusp.  The lower edge is independent of n. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open scoped UpperHalfPlane
namespace GoldbachBelowTwo.Hydra051.Direct57

/-- For every frequency in (N,2N], the full moving integration interval
lies above 1/q and below 16/q. No integer rounding is used. -/
theorem moving {N Q r : ℝ} (hp : 0 < N) (hq : 0 < Q) (hn : N < r) (hn' : r ≤ 2*N) :
    let t := 2 * Real.pi * r * (Q / (16*N))
    0 < t ∧ 1 / Q ≤ 1 / t ∧ 2 / t ≤ 16 / Q := by
  intro t
  have hr := hp.trans hn
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ Q := by
    unfold t
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 16*N)]
    have h : 2 * Real.pi * r ≤ 16*N := by
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hr.le]
    exact (mul_le_mul_of_nonneg_right h hq.le).trans_eq (mul_comm _ _)
  have hl : 2*Q ≤ 16*t := by
    unfold t
    rw [← mul_div_assoc,← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 16*N)]
    have h : 2*N ≤ 2 * Real.pi * r := by
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hr.le]
    nlinarith [mul_le_mul_of_nonneg_right h hq.le]
  exact ⟨ht, one_div_le_one_div_of_le ht hu, (div_le_div_iff₀ ht hq).mpr hl⟩

/-- The extension at y≤0 has no role on the rectangle. -/
theorem continuous_slice {L U : ℝ} (hL : 0 < L) {u : ℍ → ℂ} (hc : Continuous u) :
    let F := fun y x => if hy : 0 < y then u (hpt x y hy) else 0
    ContinuousOn (Function.uncurry F) (Set.Icc L U ×ˢ Set.Icc 0 1) ∧
    ∀ y ∈ Set.Icc L U, Continuous (F y) := by
  intro F
  constructor
  · let g : ℝ × ℝ → ℍ := fun p => hpt p.2 (max L p.1) (hL.trans_le (le_max_left _ _))
    have hg : Continuous g := by unfold g hpt; fun_prop
    refine (hc.comp hg).continuousOn.congr ?_
    intro p hp
    simp only [F, Function.uncurry, dif_pos (hL.trans_le hp.1.1), Function.comp_apply, g,
      max_eq_right hp.1.1]
  · intro y hy
    simp only [F, dif_pos (hL.trans_le hy.1)]
    exact hc.comp (show Continuous (fun x => hpt x y (hL.trans_le hy.1)) by unfold hpt; fun_prop)

#print axioms moving
#print axioms continuous_slice
end GoldbachBelowTwo.Hydra051.Direct57
