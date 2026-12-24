import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
namespace GoldbachBelowTwo.Hydra051.Independent


namespace R17

namespace N12

open Real.smoothTransition

/-- The difference of two adjacent smooth steps, with values in ℂ. -/
def η (x : ℝ) : ℂ :=
  Complex.ofReal (Real.smoothTransition (x + 1) - Real.smoothTransition x)

theorem smooth_η : ContDiff ℝ (⊤ : ℕ∞) η := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact Complex.ofRealCLM.contDiff.comp
    ((h.comp (contDiff_id.add contDiff_const)).sub h)

theorem η_zero {x : ℝ} (hx : x ≤ -1 ∨ 1 ≤ x) : η x = 0 := by
  rcases hx with hx | hx
  · simp [η, zero_of_nonpos (show x + 1 ≤ 0 by linarith),
      zero_of_nonpos (show x ≤ 0 by linarith)]
  · simp [η, one_of_one_le (show 1 ≤ x + 1 by linarith), one_of_one_le hx]

theorem compact_η : HasCompactSupport η := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
  intro x hx
  simp only [Set.mem_Icc] at hx
  apply η_zero
  by_cases h : x ≤ -1
  · exact Or.inl h
  · exact Or.inr (le_of_not_ge fun h' ↦ hx ⟨le_of_not_ge h, h'⟩)

theorem η_pair {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) : η y + η (y - 1) = 1 := by
  unfold η
  rw [sub_add_cancel, one_of_one_le (show 1 ≤ y + 1 by linarith),
    zero_of_nonpos (show y - 1 ≤ 0 by linarith), ← Complex.ofReal_add]
  simp

/-- The two possible terms are indexed by -⌊x⌋ and -⌊x⌋ - 1. -/
theorem periodize_η (x : ℝ) : ∑' k : ℤ, η (x + k) = 1 := by
  let m : ℤ := -⌊x⌋
  have h₀ : 0 ≤ x + (m : ℝ) := by
    rw [show m = -⌊x⌋ from rfl, Int.cast_neg]
    linarith [Int.floor_le x]
  have h₁ : x + (m : ℝ) < 1 := by
    rw [show m = -⌊x⌋ from rfl, Int.cast_neg]
    linarith [Int.lt_floor_add_one x]
  rw [tsum_eq_sum (s := {m, m - 1})]
  · rw [Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.sum_singleton, Int.cast_sub, Int.cast_one, ← add_sub_assoc]
    exact η_pair h₀ h₁
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    apply η_zero
    rcases (show k ≤ m - 2 ∨ m + 1 ≤ k by omega) with h | h
    · have h' : (k : ℝ) ≤ (m : ℝ) - 2 := by exact_mod_cast h
      left
      linarith
    · have h' : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
      right
      linarith

/-- Smooth partition of unity by integer translates. The inner top is C^∞. -/
theorem exists_smooth_bump :
    ∃ f : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      ∀ x : ℝ, ∑' k : ℤ, f (x + k) = 1 :=
  ⟨η, smooth_η, compact_η, periodize_η⟩

/-- The unannotated top is C^ω. Compact support forces analytic functions to vanish. -/
theorem not_exists_top_bump :
    ¬ ∃ f : ℝ → ℂ, ContDiff ℝ ⊤ f ∧ HasCompactSupport f ∧
      ∀ x : ℝ, ∑' k : ℤ, f (x + k) = 1 := by
  rintro ⟨f, hf, hc, hp⟩
  obtain ⟨K, hK, hz⟩ := exists_compact_iff_hasCompactSupport.mpr hc
  obtain ⟨a, ha⟩ := hK.bddAbove
  have he : f =ᶠ[𝓝 (a + 1)] (fun _ ↦ (0 : ℂ)) := by
    filter_upwards [Ioi_mem_nhds (show a < a + 1 by linarith)] with y hy
    exact hz y (fun h ↦ (not_le_of_gt hy) (ha h))
  have hzero : f = fun _ ↦ (0 : ℂ) :=
    hf.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const he
  have h := hp 0
  simp [hzero] at h

#print axioms smooth_η
#print axioms compact_η
#print axioms periodize_η
#print axioms exists_smooth_bump
#print axioms not_exists_top_bump

end N12
end R17
end GoldbachBelowTwo.Hydra051.Independent
